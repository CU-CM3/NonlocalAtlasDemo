<script setup>
defineProps( { name: String } );
const icons = {
    measure:
        'M7.5 17.5a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0Zm14 0a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0ZM5 15C5 2 19 2 19 15M12 5.3V9M7.2 7.2l2 2.2m7.6-2.2-2 2.2M7.5 17.5h9',
    arrows: 'M6.5 18a2.3 2.3 0 1 1-4.6 0 2.3 2.3 0 1 1 4.6 0ZM5 15.6C7.8 6.4 14.2 4.4 21.3 6M16 2l5.5 4-4 5.5',
    turn: 'M4 11a8 8 0 0 1 15-3M20 4v5h-5M20 13a8 8 0 0 1-15 3M4 20v-5h5M15 12a3 3 0 1 1-6 0 3 3 0 0 1 6 0Z',
    common: 'M14 12a6 6 0 1 1-12 0 6 6 0 0 1 12 0Zm8 0a6 6 0 1 1-12 0 6 6 0 0 1 12 0Z',
    flight: 'm4 17 7-8 5-4 5-2-2 5-4 5-8 7 1-5-4 2Zm6-6-5-1-3 3 5 1m6 0 1 5-3 3-1-5M2 22l3-3m8-10 2 2',
    land: 'M12 2v11m-4-4 4 4 4-4M7 13l-5 5 10 4 10-4-5-5M9 17l3 1 3-1',
    orbit: 'M19 12a7 7 0 1 1-14 0 7 7 0 0 1 14 0ZM4.1 12.9C.4 16.6-.2 19.5 4 19c6.4-.9 17.8-9.2 17.5-12.6C21.4 5 19.6 4.8 17 5.5',
    saved: 'M6 3h12v18l-6-4-6 4V3ZM9 9l2 2 4-4',
    experiment: 'M3 3v18h18M6 6l4 6 5 2 6 1M6 6l4 2 5 1 6 1',
    download: 'M12 3v13m-5-5 5 5 5-5M4 16v5h16v-5',
    citations:
        'M7 5a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0Zm15 0a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0ZM15 18a3 3 0 1 1-6 0 3 3 0 1 1 6 0ZM5.8 7.3l4.6 8m7.8-8-4.6 8',
    compare: 'M12 3v18M9 6H3v12h6M15 6h6v12h-6M4 9h4M16 9h4',
    sections:
        'M2 2h7v7H2ZM2 15h7v7H2ZM22 5.5a3.5 3.5 0 1 1-7 0 3.5 3.5 0 1 1 7 0ZM22 18.5a3.5 3.5 0 1 1-7 0 3.5 3.5 0 1 1 7 0Z',
    timeline: 'M3 20h18M5 16v-4m5 4V7m5 9V3m5 13V9',
    play: 'M6 4v16l14-8Z',
    pause: 'M8 4v16m8-16v16',
    checks: 'M10 2.2a10 10 0 1 0 11.8 11.8H10ZM14 2.2V10h7.8a10 10 0 0 0-7.8-7.8ZM10 14l-5 5',
    search: 'M18 10.5A7.5 7.5 0 1 1 3 10.5a7.5 7.5 0 0 1 15 0Zm-2.2 5.3L21 21',
    close: 'm6 6 12 12M6 18 18 6',
    back: 'M20 12H4m7-7-7 7 7 7',
    open: 'M6 18 18 6M7 6h11v11',
    next: 'm9 6 6 6-6 6',
    previous: 'm15 6-6 6 6 6',
    focus: 'M9 4H4v5m11-5h5v5M4 15v5h5m6 0h5v-5M15 12a3 3 0 1 1-6 0 3 3 0 1 1 6 0Z',
    routes: 'M7 7a2 2 0 1 1-4 0 2 2 0 1 1 4 0Zm14 10a2 2 0 1 1-4 0 2 2 0 1 1 4 0ZM7 7h9a2.5 2.5 0 0 1 0 5H8a2.5 2.5 0 0 0 0 5h9',
    guide: 'M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0ZM9 9a3 3 0 1 1 4.5 2.6C12.5 12 12 12.5 12 14m0 3v.2',
    plus: 'M4 12h16M12 4v16',
    minus: 'M4 12h16',
    path: 'M7 18a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0Zm7-10a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0Zm8 7a2.5 2.5 0 1 1-5 0 2.5 2.5 0 1 1 5 0ZM6 16l4-6m3.5-.4L18 13',
    reverse: 'M3 7h17m-5-5 5 5-5 5M21 17H4m5 5-5-5 5-5',
    star: 'M12 1.5c1.2 8 2.5 9.3 10.5 10.5-8 1.2-9.3 2.5-10.5 10.5C10.8 14.5 9.5 13.2 1.5 12 9.5 10.8 10.8 9.5 12 1.5Z',
    book: 'M12 6C9 4 6 4 2 5v14c4-1 7-1 10 1 3-2 6-2 10-1V5c-4-1-7-1-10 1Zm0 0v14',
    expand: 'm5 15 7-7 7 7',
    collapse: 'm5 9 7 7 7-7',
    maximize: 'M9 4H4v5m11-5h5v5M4 15v5h5m6 0h5v-5M5 5l5 5m4 4 5 5',
    list: 'M8 5h13M8 12h13M8 19h13M3 5h.6M3 12h.6M3 19h.6',
};
</script>

<template>
    <svg
        class="map-icon"
        viewBox="0 0 24 24"
        width="19"
        height="19"
        fill="none"
        stroke="currentColor"
        stroke-width="1.65"
        stroke-linecap="round"
        stroke-linejoin="round"
        aria-hidden="true"
    >
        <template v-if="name === 'galaxy'">
            <ellipse cx="12" cy="12" rx="12" ry="4.2" transform="rotate(-37 12 12)" />
            <path :d="icons.star" transform="translate(4 4) scale(.667)" fill="currentColor" />
            <circle cx="5.1" cy="4.9" r="1.3" stroke="none" fill="currentColor" />
            <circle cx="18.9" cy="19.1" r="1.3" stroke="none" fill="currentColor" />
        </template>
        <path v-else :d="icons[ name ]" />
    </svg>
</template>
