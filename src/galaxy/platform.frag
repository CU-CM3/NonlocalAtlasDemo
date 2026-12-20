// Local z points up. The metal platform, hinges and inlaid lights belong to
// one result. The soft shadow uses the same footprint as in orbit.
float inlay(float d, float radius, float px) {
    return (1. - smoothstep(radius, radius + px, abs(d))) * min(1., 2. * radius / px);
}

vec3 platform(float shadow) {
    vec3 n = normalize(cross(dFdx(receiver), dFdy(receiver)));
    float sun = max(0., dot(n, light));
    vec2 q = abs(receiver.xy);
    float px = clamp(.59 * length(fwidth(receiver)), .002, .27);
    float side = 1. - smoothstep(-.08, -.018, receiver.z);
    float detail = 1. - smoothstep(.023, .071, px);
    #if ROUND_DECK
    // The dishes sit on turntables. Extend the radial seams down
    // the skirt and alternate ribs with the four service hatches.
    float radius = length(q);
    float edge = 1.52 - radius;
    float turns = atan(q.y, max(.0001, q.x)) * .15915494;
    float spoke = abs(fract(16. * turns + .5) - .5);
    float slat = abs(fract(96. * turns) - .5);
    #else
    vec2 gap = vec2(1.52, 1.82) - q;
    float edge = min(min(gap.x, gap.y), .7071 * (gap.x + gap.y - .35));
    float slat = abs(fract((q.x + q.y) * 6.) - .5);
    #endif
    float ribs = smoothstep(.19, .34, slat) * (1. - smoothstep(.03, .11, px));

    // Paint over a dark skirt, with a milled bevel and a thin inset groove.
    vec3 metal = mix(vec3(.054,.091,.139), vec3(.08,.129,.181), q.y * .45);
    metal *= 1. - side * (.68 + .16 * ribs);
    metal *= 1. + .9 * inlay(edge - .049, .035, px);
    metal *= 1. - .68 * inlay(edge - .124, .022, px);
    metal *= 1. - .49 * inlay(receiver.z + .171, .021, px);

    #if ROUND_DECK
    float line = min(.39 * radius * spoke, abs(radius - 1.235));
    float corners = smoothstep(.05, .21, spoke);
    float latch = (1. - smoothstep(.048, .048 + px, min(q.x, q.y)))
        * (1. - smoothstep(.078, .078 + px, edge));
    float vent = smoothstep(.07, .18, spoke) * inlay(radius - 1.32, .036, px);
    float grate = abs(fract(128. * turns) - .5);
    metal *= 1. - vent * detail * (.33 + .51 * smoothstep(.13, .35, grate));
    #else
    vec2 seam = abs(fract(receiver.xy + .5) - .5);
    float line = min(seam.x, seam.y);
    float corners = smoothstep(.9, 1.13, q.x) * smoothstep(1.19, 1.35, q.y);
    float latch = inlay(q.x - .93, .067, px) * inlay(q.y - 1.795, .075, px);
    float vent = inlay(q.x - .68, .17, px) * inlay(q.y - 1.39, .074, px);
    float grate = abs(fract(q.x * 20.) - .5);
    metal *= 1. - vent * detail * (.26 + .54 * smoothstep(.06, .26, grate));
    float stud = length(q - vec2(1.147,1.439));
    metal *= 1. + detail * (1.09 * inlay(stud - .046, .009, px) - .54 * inlay(stud, .032, px));
    #endif
    metal *= 1. - .51 * inlay(line, .007, px);
    metal *= 1. + .24 * inlay(line - .018, .009, px);
    vec3 surface = metal * (.52 + .75 * sun) * (1. - shadow);
    surface = mix(surface, vec3(.21,.32,.47) * (.64 + .36 * sun), latch);
    #if ROUND_DECK
    float inset = inlay(edge - .149, .023, px);
    #else
    float inset = inlay(edge - .208, .022, px);
    #endif
    float strip = inlay(receiver.z + .119, .022, px) * step(.42, side);
    float glow = (.6 * corners + .094 + strength * .28) * inset;
    glow += strip * (.22 + .5 * corners + .2 * strength);
    surface += tint * glow * (1. - .7 * shadow);
    return surface;
}

