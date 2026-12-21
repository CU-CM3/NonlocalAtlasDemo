// All instances of a shape share geometry. Bodies have a uniform scale.
#if defined(PLANET) || defined(RINGS)
    attribute vec3 sunlight;
    uniform bool orbitLit;
    varying vec3 light;
#endif
#ifdef FLARE
    varying vec3 radial;
#endif
#ifdef RINGS
    varying vec3 offset;
#endif
#ifdef PLANET
    attribute vec3 seaColor;
    attribute vec3 landColor;
    attribute vec3 iceColor;
    attribute vec3 ringAxis;
    attribute vec2 parameters;
    varying vec3 sea;
    varying vec3 land;
    varying vec3 ice;
    varying vec3 belt;
    varying vec2 geology;
#else
    varying vec3 tint;
#endif
#ifndef HALO
    varying vec3 local;
#else
    varying vec3 bodyCenter;
#endif
#if !defined(RINGS) && !defined(FLARE)
    varying vec3 eye;
    #ifndef HALO
        varying vec3 normalInView;
    #endif
#endif

// Only planets, their rings and their atmospheres can be flight endpoints.
#if defined(VOYAGE) && !defined(STAR) && !defined(FLARE)
    #define VOYAGE_PLANET
    uniform vec3 origin;
    uniform vec3 destination;
    varying float focus;
#endif
void main() {
    #ifdef VOYAGE_PLANET
        vec3 center = instanceMatrix[3].xyz;
        focus = 1. - step(.01,min(distance(center,origin),distance(center,destination)));
    #endif
    mat4 model = modelViewMatrix * instanceMatrix;
    vec4 v = model * vec4(position, 1.);
    #if defined(PLANET) || defined(RINGS)
        light = orbitLit ? mat3(modelViewMatrix) * sunlight : sunlight;
    #endif
    #ifdef RINGS
        offset = mat3(model) * position / length(model[0].xyz);
    #endif
    #ifdef PLANET
        sea = seaColor;
        land = landColor;
        ice = iceColor;
        belt = mat3(modelViewMatrix) * ringAxis;
        geology = parameters;
    #else
        tint = instanceColor;
    #endif
    #if defined(FLARE)
        // The lens flare always faces the observer, even when the system rolls.
        local = position * vec3(15., 9., 1.);
        radial = local * mat3(model);
        v = model[3];
        v.xy += local.xy * length(model[0].xyz);
    #elif defined(HALO)
        // The halo needs only the optical path length through the atmosphere.
        // Cast each ray from a plane behind the planet to keep it occluded.
        float radius = length(model[0].xyz);
        v = model[3];
        // A flight can leave a planet behind or just outside the frustum.
        // Only a sphere in front of the eye has two finite tangent slopes.
        if (v.z >= -radius) {
            gl_Position = vec4(2.,2.,2.,1.);
            return;
        }
        bodyCenter = v.xyz / radius;
        // Bound the two tangents to the sphere along each screen axis.
        vec2 slope = abs(v.xy / v.z);
        float ratio = radius / -v.z;
        float delta = 1. - ratio * ratio;
        vec2 extent = (slope * ratio + sqrt(slope * slope + delta)) / delta;
        v.xy += position.xy * radius * extent;
        v.xyz *= (v.z - radius) / v.z;
    #else
        local = position;
    #endif
    #if !defined(RINGS) && !defined(FLARE)
        #ifndef HALO
            normalInView = mat3(model) * normal;
        #endif
        eye = -v.xyz;
    #endif
    gl_Position = projectionMatrix * v;
}
