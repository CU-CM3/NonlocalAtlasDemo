uniform bool closeUp;
uniform float ringVisibility;
varying vec3 sea;
varying vec3 land;
varying vec3 ice;
varying vec3 light;
varying vec3 belt;
varying vec2 geology;
varying vec3 local;
varying vec3 normalInView;
varying vec3 eye;
#ifdef VOYAGE
    varying float focus;
#endif

float terrain(vec3 p, float footprint) {
    // Fade the octaves that a pixel cannot resolve. Small worlds keep their coastlines.
    float value = .515;
    float weight = .512;
    for (int i = 0; i < 7; i++) {
        if (footprint >= 1.65) break;
        value += weight * (noise3(p) - .5) * (1. - smoothstep(.36, 1.65, footprint));
        p = p.yzx * 2.035 + vec3(5.4, 3.1, 1.7);
        weight *= .512;
        footprint *= 2.035;
    }
    return value;
}

// Derive the local slope from the same height field that sets the color.
// Tangents on the unit sphere keep the relief independent of zoom and avoid
// the texture seam and polar pinching of a latitude-longitude normal map.
vec3 terrainNormal(vec3 n, float height, float strength) {
    vec3 dx = dFdx(n), dy = dFdy(n);
    vec3 u = cross(dy, n), v = cross(n, dx);
    vec3 slope = (u * dFdx(height) + v * dFdy(height)) / max(1e-10, dot(dx, u));
    return normalize(n - strength * slope / (1. + .024 * length(slope)));
}

void main() {
    vec3 n = normalize(normalInView);
    vec3 view = normalize(eye);
    float seed = geology.x;
    vec3 sun = normalize(light);
    vec3 normalOnGlobe = normalize(local);
    float pixel = min(.62, 2.2 * length(fwidth(normalOnGlobe)));
    float distant = smoothstep(.048, .31, pixel);
    vec3 p = normalOnGlobe * 3.4 + vec3(seed, seed * .32, .65);
    float warp = terrain(p * .84, pixel * .84);
    float altitude = terrain(p + (warp - .5) * 1.37, pixel);
    float ridge = terrain(p * 5.8 + 3. * altitude, pixel * 5.8);
    float detail = mix(noise3(p * 156.), .5, smoothstep(.003,.022,pixel));
    float relief = altitude + .22 * (ridge - .5) + .018 * detail;
    float coast = smoothstep(.48 - .073 * distant, .507 + .09 * distant, relief);
    float water = smoothstep(.27, .55, relief);
    float polar = smoothstep(.79, .99, abs(normalOnGlobe.y) + (warp - .5) * .43);
    vec3 ocean = sea * (.24 + .87 * water) + ice * .08 * pow(water, 7.);
    vec3 rock = mix(land, ice * .83, smoothstep(.53, .75, relief));
    rock *= .61 + .62 * ridge + .13 * detail;
    vec3 albedo = mix(ocean, rock, coast);
    albedo = mix(albedo, ice, polar * .8);
    float weather = terrain(p * 2.8 + vec3(warp * 4., ridge * .47, 0.), pixel * 2.8);
    float clouds = smoothstep(.51,.724,weather);
    float height = max(.495, relief) + .046 * clouds;
    float slope = .018;
    int kind = int(geology.y + .5);
    if (kind == 1) {
        float latitude = normalOnGlobe.y * 37. + warp * 6. + ridge * 1.7 + (weather - .5) * 1.25;
        float band = .47 + .29 * sin(latitude) * (1. - smoothstep(.16,.5,pixel));
        band += .13 * cos(latitude * 2.64) * (1. - distant) + .24 * (detail - .5);
        band += .09 * sin(latitude * 7.7 + ridge * 8.) * (1. - smoothstep(.012,.08,pixel));
        albedo = mix(sea, land, band);
        albedo = mix(albedo, ice, clouds * .42);
        height = .18 * (weather + band);
        slope = .008;
        coast = 1.;
    } else if (kind == 2) {
        float fissure = abs(warp + .039 * (ridge - .5) - .55);
        float crack = 1. - smoothstep(.001,.011 + .22 * pixel,fissure);
        crack *= 1. - smoothstep(.024,.17,pixel);
        float frost = smoothstep(.38,.68,relief + .06 * polar);
        albedo = mix(albedo, ice, .35 * frost + .2 * clouds);
        albedo = mix(albedo, sea, .76 * crack * frost);
        height -= .059 * crack;
        slope = .021;
    } else if (kind == 3) {
        float mesa = smoothstep(.51,.68,relief);
        float strata = sin(184. * relief + ridge) * (1. - smoothstep(.01,.07,pixel));
        albedo *= 1. + coast * (.09 * strata + .18 * (ridge - .5));
        albedo = mix(albedo, ice, .25 * clouds);
        height += .098 * mesa + .013 * strata * coast;
        slope = .027;
    } else {
        albedo = mix(albedo, ice, clouds * (.48 - .27 * distant));
    }
    float diffuse = dot(n, sun);
    float day = smoothstep(-.21, .34, diffuse);
    float fineDetail = 1. - smoothstep(.022,.12,pixel);
    vec3 terrainN = terrainNormal(n, height, slope * fineDetail * (.58 + .42 * day));
    float shade = max(0.,dot(terrainN,sun));
    float shine = pow(clamp(dot(reflect(-sun,n), view), 0., 1.), 46.);
    float rim = pow(1. - clamp(dot(n, view), 0., 1.), 3.45);
    float scatter = .14 + .86 * day;
    vec3 lit = albedo * (.053 + .213 * day + day * 1.065 * shade);
    lit += (1. - coast) * (1. - clouds) * shine * (.23 + .31 * detail) * day;
    // Trace one ray to the tilted ring plane. The atmosphere still scatters
    // light in the shadow. Unringed planets have a zero plane normal.
    float incidence = dot(belt, sun);
    if (abs(incidence) > .015 && ringVisibility > 0.) {
        float t = -dot(n, belt) / incidence;
        float radius = length(n + t * sun);
        float shadow = smoothstep(1.18,1.235,radius) * (1. - smoothstep(1.60,1.68,radius));
        shadow *= .36 + .64 * smoothstep(.006,.036,abs(radius - 1.455));
        lit *= 1. - .38 * ringVisibility * shadow * step(0.,t) * day * (1. - distant);
    }
    if (closeUp) {
        // Faint survey lines give the buildings a common surface as the globe rotates.
        vec2 angles = vec2(atan(normalOnGlobe.x, normalOnGlobe.z), asin(clamp(normalOnGlobe.y, -1., 1.))) * (12. / 3.14159);
        vec2 grid = abs(fract(angles-.5)-.5) / max(fwidth(angles),vec2(.0001));
        float lines = 1. - smoothstep(.02,.95,min(grid.x, grid.y));
        lit = lit * .66 + ice * .014 + (ice * .072) * lines;
    }
    vec3 atmosphere = mix(ice, vec3(.27,.66,1.), .49);
    lit += atmosphere * rim * scatter * (1.21 - .65 * distant);
    lit += atmosphere * pow(1. - max(0.,dot(n, view)), 10.) * (.36 - .21 * distant);
    #ifdef VOYAGE
        // The two selected papers retain their colors in the shadow of a
        // star. Other planets recede into the scattered blue light.
        vec3 dusk = (.09 + .075 * max(0., terrainN.y)) * albedo + .014 * atmosphere;
        lit = mix(lit * .34 + atmosphere * .012, lit + dusk * (1. - day), focus);
    #endif
    gl_FragColor = vec4(lit, 1.);
    #include <colorspace_fragment>
}
