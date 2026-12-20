<script setup>
defineProps( { section: String, theorem: Boolean, design: String } );
</script>

<template>
    <svg
        viewBox="0 0 56 44"
        width="52"
        height="42"
        aria-hidden="true"
        fill="none"
        stroke="currentColor"
        stroke-linejoin="round"
    >
        <path d="m6 32 12-7h20l12 7v3l-13 7H19L6 35Z" fill="#112339" />
        <path d="m6 32 13 7h18l13-7" />
        <g v-if="design === 'paired'" data-design="paired">
            <path d="m11 30 1-13 6-3 6 3v15l-5 3Z" fill="#20374b" />
            <path d="M17 30V11l11-5 11 5v19l-11 5Z" fill="#1c3144" />
            <path d="m17 11 11 5 11-5-11-5Z" fill="currentColor" />
            <path
                d="M23 11V2m10 9V2M28 16v19M17 16l11 5 11-5m-22 5 11 5 11-5m-22 5 11 5 11-5"
                stroke-width="1.65"
            />
            <path d="M34 34V23l6-3 5 3v9l-6 3Z" fill="#20344e" />
            <path d="m34 23 5 3 6-3m-6 3v9" />
            <circle cx="23" cy="2" r="1.4" fill="currentColor" />
            <circle cx="33" cy="2" r="1.4" fill="currentColor" />
        </g>
        <g v-else-if="design === 'tower' || ( !design && theorem )" data-design="tower">
            <path d="m12 30 1-12 6-3 6 3v14l-6 3Z" fill="#20374b" />
            <path d="m13 18 6 3v14m0-14 6-3m-12 4 6 3m-6 1 6 3" />
            <path d="M19 30V10l10-5 9 5v20l-9 5Z" fill="#1c3144" />
            <path d="m19 10 10 5 9-5-9-5Z" fill="currentColor" />
            <path
                d="M29 9V1m0 14v20M19 16l10 5 9-5m-19 5 10 5 9-5m-19 5 10 5 9-5"
                stroke-width="1.5"
            />
            <path d="M34 34V23l6-3 5 3v9l-6 3Z" fill="#20344e" />
            <path d="m34 23 5 3 6-3m-6 3v9" />
        </g>
        <g v-else-if="design === 'rotunda'" data-design="rotunda">
            <path d="m10 25 17-8 18 8v7l-17 7-18-7Z" fill="#20374b" />
            <path d="m10 25 18 7 17-7m-17 7v7M10 29l18 7 17-7" />
            <path d="M13 17h30v9l-8 4H21l-8-4Z" fill="#142e44" />
            <path d="m13 21 8 4h14l8-4m-22-2v11m14-11v11m-7-9v9" stroke-width="1.6" />
            <path d="m11 16 9-8h16l9 8-9 5H20Z" fill="#20374b" />
            <path d="m20 21 3-7m13 7-3-7m-13-4 4-3h8l4 3v3l-4 2h-8l-4-2Z" />
            <path d="m20 10 4-3h8l4 3-4 2h-8Z" fill="currentColor" />
        </g>
        <g v-else-if="design === 'wings'" data-design="wings">
            <path d="m8 24 17-8 22 9v7l-17 7-22-9Z" fill="#20374b" />
            <path d="m8 24 22 9 17-8m-17 8v6M8 27l22 9 17-8" />
            <path d="M21 21V12l11-5 16 7v10l-10 5Z" fill="#142e44" />
            <path d="m21 12 17 7 10-5m-10 5v10m-17-12 17 7 10-5" />
            <path d="m25 12 6-3 13 5-6 3Z" fill="currentColor" />
            <path d="m14 18 14-1 14 5-13 6-15-5Z" fill="#20374b" />
            <path d="M8 27V18l10-5 17 7v10l-10 5Z" fill="#142e44" />
            <path d="m8 18 17 7 10-5m-10 5v10M8 23l17 7 10-5" />
            <path d="m12 18 6-3 13 5-6 3Z" fill="currentColor" />
        </g>
        <g v-else-if="design === 'terrace'" data-design="terrace">
            <path d="m8 24 17-8 22 9v7l-17 7-22-9Z" fill="#20374b" />
            <path d="m8 24 22 9 17-8m-17 8v6M8 27l22 9 17-8" />
            <path d="M11 24v-5l15-7 18 7v5l-14 7Z" fill="#142e44" />
            <path d="m11 19 19 7 14-7m-14 7v5" stroke-width="1.55" />
            <path d="M14 18v-5l12-5 15 6v5l-11 5Z" fill="#20374b" />
            <path d="m14 13 16 6 11-5m-11 5v5" stroke-width="1.55" />
            <path d="m20 13 7-3m-3 5 7-3m-3 5 7-3" stroke-width="2" />
        </g>
        <g v-else-if="section === 'theory'" data-design="hall">
            <path d="m9 24 15-8 19 8v8l-15 7-19-8Z" fill="#20374b" />
            <path d="m9 24 19 8 15-8m-15 8v7M9 28l19 8 15-8" />
            <path d="M13 23V13l13-6 14 6v10l-13 6Z" fill="#142e44" />
            <path d="m13 13 14 6 13-6m-13 6v10M13 18l14 6 13-6" />
            <path d="m17 13 9-4 10 4-9 4Z" fill="currentColor" />
            <path d="M39 29V17l3-2 3 2v12l-3 1Z" fill="#1b3859" />
            <ellipse cx="42" cy="17" rx="3" ry="1.7" fill="currentColor" />
        </g>
        <template v-else>
            <g v-if="design === 'figure'" data-design="figure">
                <ellipse cx="8" cy="25" rx="7" ry="5.5" fill="#18344d" stroke-width="2" />
                <ellipse cx="48" cy="25" rx="7" ry="5.5" fill="#18344d" stroke-width="2" />
                <circle cx="8" cy="25" r="1.7" fill="currentColor" />
                <circle cx="48" cy="25" r="1.7" fill="currentColor" />
            </g>
            <g v-else-if="design === 'table'" data-design="table">
                <path d="M2 17h12v16H2Z M42 17h12v16H42Z" fill="#132d45" stroke-width="1.5" />
                <path d="M8 17v16M2 22h12M2 28h12M48 17v16M42 22h12M42 28h12" stroke-width="1.5" />
            </g>
            <g v-else-if="design === 'figureTable'" data-design="figureTable">
                <ellipse cx="8" cy="25" rx="7" ry="5.5" fill="#18344d" stroke-width="2" />
                <circle cx="8" cy="25" r="1.7" fill="currentColor" />
                <path d="M42 17h12v16H42Z" fill="#132d45" stroke-width="1.5" />
                <path d="M48 17v16M42 22h12M42 28h12" stroke-width="1.5" />
            </g>
            <g v-else-if="design === 'example'" data-design="example">
                <path
                    d="M6 16h5l3 4-3 4H6l-3-4ZM6 26h5l3 4-3 4H6l-3-4ZM45 16h5l3 4-3 4h-5l-3-4ZM45 26h5l3 4-3 4h-5l-3-4Z"
                    fill="#18344d"
                    stroke-width="1.7"
                />
            </g>
            <g v-else-if="design === 'algorithm'" data-design="algorithm">
                <path d="M3 20h10v10H3ZM43 20h10v10H43Z" stroke-width="2" fill="#132d45" />
                <path
                    d="M5 15v5m6-5v5M5 30v5m6-5v5M45 15v5m6-5v5M45 30v5m6-5v5"
                    stroke-width="1.6"
                />
                <path d="M6 23h4v4H6ZM46 23h4v4H46Z" fill="currentColor" />
            </g>
            <g v-else data-design="dish">
                <path d="m14 28-9-4-4 5 9 5 4-6Zm28 0 9-4 4 5-9 5-4-6Z" />
            </g>
            <g class="receiver">
                <path d="M18 30a10 4 0 1 0 20 0c0-3-6-4-6-10h-8c0 6-6 7-6 10Z" fill="#263951" />
                <path d="M25 32h6M14 28l8 3m20-3-7 3" />
                <path d="M12 15Q18 30 32 23q9-4 7-18Z" fill="currentColor" />
                <ellipse
                    transform="rotate(-21 26 10)"
                    cx="26"
                    cy="10"
                    rx="14.2"
                    ry="5.6"
                    fill="#1b3859"
                />
                <path d="m27 12-4-10m-3 1 5-2" stroke-width="2.6" />
            </g>
        </template>
    </svg>
</template>
