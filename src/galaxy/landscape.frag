uniform vec3 sea;
uniform vec3 land;
uniform vec3 ice;
uniform vec3 daylight;
uniform float seed;
uniform float geology;
uniform float scale;
uniform float unit;

varying vec3 sampleAt;
varying vec3 inView;
varying vec4 clip;
varying vec3 heights;
varying vec3 upward;

vec3 reliefNormal(float bump) {
    vec3 n = normalize(upward);
    vec3 dx = dFdx(inView) / unit, dy = dFdy(inView) / unit;
    vec3 u = cross(dy,n), v = cross(n,dx);
    vec3 slope = (u * dFdx(bump) + v * dFdy(bump)) / max(1e-9, dot(dx,u));
    return normalize(n - slope / (1. + .39 * length(slope)));
}

void main() {
    vec2 p = sampleAt.xz;
    vec3 eye = normalize(-inView);
    float pixel = length(fwidth(p));
    vec3 stone = vec3(p, seed + 2.74);
    float layer = noise3(stone * 4.23);
    float vein = noise3(stone.yzx * 16.17 + layer * .94);
    float grain = mix(noise3(stone.zxy * 56.46 + vein), .5, smoothstep(.01,.035,pixel));
    float dust = mix(noise3(stone.yxz * 208.31 + grain), .5, smoothstep(.002,.009,pixel));
    float strata = .38 * layer + .33 * vein + .21 * grain + .08 * dust;
    float height = heights.x + .094 * (strata - .5);
    float edge = max(.006, fwidth(height));
    float rock = smoothstep(-edge,edge,height);
    float coast = 1. - smoothstep(.003,.026 + edge,abs(height));
    float wave = noise3(vec3(p * vec2(6.,41.), seed) + 2.3 * layer + .53 * vein);
    float ripple = mix(noise3(vec3(p * vec2(95.,24.),seed) + wave), .5, smoothstep(.006,.022,pixel));
    float foam = smoothstep(.44,.71,.5 * wave + .3 * vein + .2 * grain);
    float shoal = smoothstep(-.205,.006,height);
    vec3 water = mix(sea * .39, land * .59, .75 * shoal);
    water *= .69 + .25 * wave + .15 * ripple + .16 * layer;
    water = mix(water, ice, coast * (.22 + .41 * foam));

    float snow = smoothstep(.08, .32, height + .165 * (vein - .5));
    vec3 soil = mix(land * .48, ice, snow * .49);
    soil *= .32 + 1.19 * strata;
    if (geology == 1.) {
        float curl = .5 + .5 * sin(p.y * 17. + layer * 4. + heights.y * 16.);
        soil = mix(soil, land, .57 * curl);
    }
    if (geology == 2.) {
        float crack = 1. - smoothstep(.008, .054 + edge, abs(heights.y + vein * .065 - .54));
        soil = mix(soil, ice * .86, .55 * (.4 + layer));
        soil *= 1. - .61 * crack;
    }
    if (geology == 3.) {
        float line = abs(fract(height * 18. + .22 * vein) - .5);
        soil *= .78 + .22 * smoothstep(.05, .23, line);
    }

    // A small height perturbation supplies the fine slope between mesh vertices.
    float bump = mix(.0028 * wave + .0012 * ripple, .036 * strata, rock);
    vec3 n = reliefNormal(bump);
    float diffuse = max(0., dot(n, daylight));
    float glint = pow(max(0.,dot(reflect(-daylight, n), eye)), 27.);
    vec3 color = mix(water, soil, rock) * (.27 + .83 * diffuse);
    color += ice * glint * mix(.44, .035, rock);
    color *= .19 + .81 * smoothstep(-.037,.255,heights.z);
    float distance = length(inView) / scale;
    float fog = smoothstep(1., 2.59, distance);
    vec3 haze = mix(vec3(.092,.165,.257),ice * .52,.33);
    color = mix(color, haze, .86 * fog);
    vec2 frame = clip.xy / clip.w;
    float edgeShade = smoothstep(.6,1.33,length(frame));
    color *= .91 - .36 * edgeShade;
    gl_FragColor = vec4(color,1.);
    #include <colorspace_fragment>
}

