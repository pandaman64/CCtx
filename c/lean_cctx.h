#pragma once
#include <lean/lean.h>
#include <stdint.h>

#define LEAN_CCTX_PATH_MAX 64

LEAN_EXPORT void lean_initialize_cctx(void);

LEAN_EXPORT lean_object * lean_cctx_empty(void);
LEAN_EXPORT size_t lean_cctx_field_addr(b_lean_obj_arg x, size_t i);

/*
 * mkN: allocate an N-field constructor context directly.
 * Non-hole fields are the N-1 arguments in ascending field-index order;
 * field `holeIdx` is filled with an internal sentinel (never exposed to Lean).
 * The final `f` is the Lean denotation (owned); discarded here — used only by
 * the kernel via the Lean `@[extern] def` body `⟨f⟩`.
 */
LEAN_EXPORT lean_object * lean_cctx_mk1(uint8_t tag, size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk2(uint8_t tag, lean_object * x0, size_t holeIdx,
                                        lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk3(uint8_t tag, lean_object * x0, lean_object * x1,
                                        size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk4(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk5(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, size_t holeIdx,
                                        lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk6(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk7(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, size_t holeIdx, lean_object * f);
LEAN_EXPORT lean_object * lean_cctx_mk8(uint8_t tag, lean_object * x0, lean_object * x1,
                                        lean_object * x2, lean_object * x3, lean_object * x4,
                                        lean_object * x5, lean_object * x6, size_t holeIdx,
                                        lean_object * f);

LEAN_EXPORT lean_object * lean_cctx_apply(lean_object * c, lean_object * child);
LEAN_EXPORT lean_object * lean_cctx_compose(lean_object * c1, lean_object * c2);

/* Test helper: bump res RC so apply takes the shared/copy path, without leaking. */
LEAN_EXPORT lean_object * lean_cctx_test_share_apply(lean_object * c, lean_object * child);
