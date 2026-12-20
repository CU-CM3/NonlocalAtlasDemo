varying vec3 tint;
varying vec3 local;

float granules(vec3 p, float rate) {
    if (rate > 1.4) return 0.;
    return (noise3(p) - .5) * (1. - smoothstep(.32, 1.4, rate));
}

#ifdef STAR
varying vec3 normalInView;
varying vec3 eye;
void main() {
    vec3 n = normalize(local);
    float pixel = max(length(dFdx(n)), length(dFdy(n)));
    float mu = max(dot(normalize(normalInView), normalize(eye)), 0.);
    // Advection bends the fine structure around a coarser flow field.
    // The star's tint gives each system a stable patch of the lattice.
    vec3 p = n * 3.5 + 31. * tint;
    vec3 flow = vec3(noise3(p), noise3(p.yzx), noise3(p.zxy)) - .5;
    vec3 q = n * 8.5 + flow * 3.2 + 7. * tint;
    float curl = granules(q, pixel * 15.);
    float bands = granules(q.yzx * 2.4 + curl, pixel * 39.);
    float cells = granules(n * 60. + 6. * flow + bands, pixel * 74.);
    float grains = granules(n * 147. + 11. * flow, pixel * 147.);
    float heat = .24 * flow.y + .34 * curl + .46 * bands + .48 * cells + .37 * grains;
    // Limb darkening leaves the system color visible at the edge.
    // When the disk is only a few pixels wide, keep its luminous center.
    float glint = smoothstep(.015, .095, pixel);
    float light = (.72 + .28 * glint) * mu * mu + heat;
    vec3 radiance = tint * (.66 + mu * .59 + heat) + max(0., light) * vec3(1., .96, .91);
    gl_FragColor = vec4(radiance, 1.);
    #include <colorspace_fragment>
}
#else
varying vec3 radial;
uniform bool showStreak;
void main() {
    float d = length(local.xy);
    float pixel = fwidth(local.y);
    float edge = max(0., d - 1.);
    float haze = .54 * exp(-1.44 * edge) + .29 * exp(-.45 * d);
    // Coronal rays rotate with the star. The broad halo and the narrow
    // camera streak stay in the image plane.
    if (d < 2.5) {
        vec3 n = normalize(radial);
        vec3 p = n * 3.5 + 31. * tint;
        float flow = granules(p.yzx, pixel * 4.);
        // Curve the streamers out from the active regions on the limb.
        vec3 r = n + edge * cross(n, p.yzx * .029) * flow;
        float knots = granules(p * 2.1 + edge * 2., pixel * 9.);
        float rays = granules(r * 28. + vec3(edge,0.,-edge) * 3., pixel * 32.);
        float wisps = granules(r * 79. + edge * 6., pixel * 85.);
        float plume = clamp(.45 + .48 * knots + .57 * rays + .32 * wisps + .41 * flow, 0., 1.);
        float arc = 1. - smoothstep(.01, .14 + pixel * 3., abs(knots - edge * 1.8 + .087));
        haze += (.09 * arc + .48 * plume - .11) * exp(-edge / (.07 + .39 * plume))
            * (1. - smoothstep(1.8, 2.5, d));
    }
    float y = abs(local.y);
    // On a two-system chart a horizontal streak can mimic a paper link.
    float streak = showStreak
        ? (exp(-y / max(.018, .43 * pixel)) + .32 * exp(-y * 12.))
            * exp(-abs(.31 * local.x)) * (1. - smoothstep(9.,15.,abs(local.x)))
        : 0.;
    float opacity = haze * (1. - smoothstep(6.,9.,d)) + 1.26 * streak;
    #ifdef VOYAGE
        opacity *= .78;
    #endif
    gl_FragColor = vec4(tint + .62 * streak, clamp(opacity, 0., 1.));
    #include <colorspace_fragment>
}
#endif
