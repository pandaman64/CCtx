module

import CCtx
import CCtx.Examples.Helpers

/-!
Constructors with many boxed fields.

Lean keeps at most 255 object fields on one constructor object. A constructor
with 256 boxed fields stores the extras in a spill object, so holes in those
fields exercise spill-path handling.
-/

namespace CCtx.Examples.Spill
open CCtx.Examples.Helpers

structure Wide255 where
  f000 : Nat
  f001 : Nat
  f002 : Nat
  f003 : Nat
  f004 : Nat
  f005 : Nat
  f006 : Nat
  f007 : Nat
  f008 : Nat
  f009 : Nat
  f010 : Nat
  f011 : Nat
  f012 : Nat
  f013 : Nat
  f014 : Nat
  f015 : Nat
  f016 : Nat
  f017 : Nat
  f018 : Nat
  f019 : Nat
  f020 : Nat
  f021 : Nat
  f022 : Nat
  f023 : Nat
  f024 : Nat
  f025 : Nat
  f026 : Nat
  f027 : Nat
  f028 : Nat
  f029 : Nat
  f030 : Nat
  f031 : Nat
  f032 : Nat
  f033 : Nat
  f034 : Nat
  f035 : Nat
  f036 : Nat
  f037 : Nat
  f038 : Nat
  f039 : Nat
  f040 : Nat
  f041 : Nat
  f042 : Nat
  f043 : Nat
  f044 : Nat
  f045 : Nat
  f046 : Nat
  f047 : Nat
  f048 : Nat
  f049 : Nat
  f050 : Nat
  f051 : Nat
  f052 : Nat
  f053 : Nat
  f054 : Nat
  f055 : Nat
  f056 : Nat
  f057 : Nat
  f058 : Nat
  f059 : Nat
  f060 : Nat
  f061 : Nat
  f062 : Nat
  f063 : Nat
  f064 : Nat
  f065 : Nat
  f066 : Nat
  f067 : Nat
  f068 : Nat
  f069 : Nat
  f070 : Nat
  f071 : Nat
  f072 : Nat
  f073 : Nat
  f074 : Nat
  f075 : Nat
  f076 : Nat
  f077 : Nat
  f078 : Nat
  f079 : Nat
  f080 : Nat
  f081 : Nat
  f082 : Nat
  f083 : Nat
  f084 : Nat
  f085 : Nat
  f086 : Nat
  f087 : Nat
  f088 : Nat
  f089 : Nat
  f090 : Nat
  f091 : Nat
  f092 : Nat
  f093 : Nat
  f094 : Nat
  f095 : Nat
  f096 : Nat
  f097 : Nat
  f098 : Nat
  f099 : Nat
  f100 : Nat
  f101 : Nat
  f102 : Nat
  f103 : Nat
  f104 : Nat
  f105 : Nat
  f106 : Nat
  f107 : Nat
  f108 : Nat
  f109 : Nat
  f110 : Nat
  f111 : Nat
  f112 : Nat
  f113 : Nat
  f114 : Nat
  f115 : Nat
  f116 : Nat
  f117 : Nat
  f118 : Nat
  f119 : Nat
  f120 : Nat
  f121 : Nat
  f122 : Nat
  f123 : Nat
  f124 : Nat
  f125 : Nat
  f126 : Nat
  f127 : Nat
  f128 : Nat
  f129 : Nat
  f130 : Nat
  f131 : Nat
  f132 : Nat
  f133 : Nat
  f134 : Nat
  f135 : Nat
  f136 : Nat
  f137 : Nat
  f138 : Nat
  f139 : Nat
  f140 : Nat
  f141 : Nat
  f142 : Nat
  f143 : Nat
  f144 : Nat
  f145 : Nat
  f146 : Nat
  f147 : Nat
  f148 : Nat
  f149 : Nat
  f150 : Nat
  f151 : Nat
  f152 : Nat
  f153 : Nat
  f154 : Nat
  f155 : Nat
  f156 : Nat
  f157 : Nat
  f158 : Nat
  f159 : Nat
  f160 : Nat
  f161 : Nat
  f162 : Nat
  f163 : Nat
  f164 : Nat
  f165 : Nat
  f166 : Nat
  f167 : Nat
  f168 : Nat
  f169 : Nat
  f170 : Nat
  f171 : Nat
  f172 : Nat
  f173 : Nat
  f174 : Nat
  f175 : Nat
  f176 : Nat
  f177 : Nat
  f178 : Nat
  f179 : Nat
  f180 : Nat
  f181 : Nat
  f182 : Nat
  f183 : Nat
  f184 : Nat
  f185 : Nat
  f186 : Nat
  f187 : Nat
  f188 : Nat
  f189 : Nat
  f190 : Nat
  f191 : Nat
  f192 : Nat
  f193 : Nat
  f194 : Nat
  f195 : Nat
  f196 : Nat
  f197 : Nat
  f198 : Nat
  f199 : Nat
  f200 : Nat
  f201 : Nat
  f202 : Nat
  f203 : Nat
  f204 : Nat
  f205 : Nat
  f206 : Nat
  f207 : Nat
  f208 : Nat
  f209 : Nat
  f210 : Nat
  f211 : Nat
  f212 : Nat
  f213 : Nat
  f214 : Nat
  f215 : Nat
  f216 : Nat
  f217 : Nat
  f218 : Nat
  f219 : Nat
  f220 : Nat
  f221 : Nat
  f222 : Nat
  f223 : Nat
  f224 : Nat
  f225 : Nat
  f226 : Nat
  f227 : Nat
  f228 : Nat
  f229 : Nat
  f230 : Nat
  f231 : Nat
  f232 : Nat
  f233 : Nat
  f234 : Nat
  f235 : Nat
  f236 : Nat
  f237 : Nat
  f238 : Nat
  f239 : Nat
  f240 : Nat
  f241 : Nat
  f242 : Nat
  f243 : Nat
  f244 : Nat
  f245 : Nat
  f246 : Nat
  f247 : Nat
  f248 : Nat
  f249 : Nat
  f250 : Nat
  f251 : Nat
  f252 : Nat
  f253 : Nat
  f254 : Nat
  deriving Repr

structure Wide256 where
  f000 : Nat
  f001 : Nat
  f002 : Nat
  f003 : Nat
  f004 : Nat
  f005 : Nat
  f006 : Nat
  f007 : Nat
  f008 : Nat
  f009 : Nat
  f010 : Nat
  f011 : Nat
  f012 : Nat
  f013 : Nat
  f014 : Nat
  f015 : Nat
  f016 : Nat
  f017 : Nat
  f018 : Nat
  f019 : Nat
  f020 : Nat
  f021 : Nat
  f022 : Nat
  f023 : Nat
  f024 : Nat
  f025 : Nat
  f026 : Nat
  f027 : Nat
  f028 : Nat
  f029 : Nat
  f030 : Nat
  f031 : Nat
  f032 : Nat
  f033 : Nat
  f034 : Nat
  f035 : Nat
  f036 : Nat
  f037 : Nat
  f038 : Nat
  f039 : Nat
  f040 : Nat
  f041 : Nat
  f042 : Nat
  f043 : Nat
  f044 : Nat
  f045 : Nat
  f046 : Nat
  f047 : Nat
  f048 : Nat
  f049 : Nat
  f050 : Nat
  f051 : Nat
  f052 : Nat
  f053 : Nat
  f054 : Nat
  f055 : Nat
  f056 : Nat
  f057 : Nat
  f058 : Nat
  f059 : Nat
  f060 : Nat
  f061 : Nat
  f062 : Nat
  f063 : Nat
  f064 : Nat
  f065 : Nat
  f066 : Nat
  f067 : Nat
  f068 : Nat
  f069 : Nat
  f070 : Nat
  f071 : Nat
  f072 : Nat
  f073 : Nat
  f074 : Nat
  f075 : Nat
  f076 : Nat
  f077 : Nat
  f078 : Nat
  f079 : Nat
  f080 : Nat
  f081 : Nat
  f082 : Nat
  f083 : Nat
  f084 : Nat
  f085 : Nat
  f086 : Nat
  f087 : Nat
  f088 : Nat
  f089 : Nat
  f090 : Nat
  f091 : Nat
  f092 : Nat
  f093 : Nat
  f094 : Nat
  f095 : Nat
  f096 : Nat
  f097 : Nat
  f098 : Nat
  f099 : Nat
  f100 : Nat
  f101 : Nat
  f102 : Nat
  f103 : Nat
  f104 : Nat
  f105 : Nat
  f106 : Nat
  f107 : Nat
  f108 : Nat
  f109 : Nat
  f110 : Nat
  f111 : Nat
  f112 : Nat
  f113 : Nat
  f114 : Nat
  f115 : Nat
  f116 : Nat
  f117 : Nat
  f118 : Nat
  f119 : Nat
  f120 : Nat
  f121 : Nat
  f122 : Nat
  f123 : Nat
  f124 : Nat
  f125 : Nat
  f126 : Nat
  f127 : Nat
  f128 : Nat
  f129 : Nat
  f130 : Nat
  f131 : Nat
  f132 : Nat
  f133 : Nat
  f134 : Nat
  f135 : Nat
  f136 : Nat
  f137 : Nat
  f138 : Nat
  f139 : Nat
  f140 : Nat
  f141 : Nat
  f142 : Nat
  f143 : Nat
  f144 : Nat
  f145 : Nat
  f146 : Nat
  f147 : Nat
  f148 : Nat
  f149 : Nat
  f150 : Nat
  f151 : Nat
  f152 : Nat
  f153 : Nat
  f154 : Nat
  f155 : Nat
  f156 : Nat
  f157 : Nat
  f158 : Nat
  f159 : Nat
  f160 : Nat
  f161 : Nat
  f162 : Nat
  f163 : Nat
  f164 : Nat
  f165 : Nat
  f166 : Nat
  f167 : Nat
  f168 : Nat
  f169 : Nat
  f170 : Nat
  f171 : Nat
  f172 : Nat
  f173 : Nat
  f174 : Nat
  f175 : Nat
  f176 : Nat
  f177 : Nat
  f178 : Nat
  f179 : Nat
  f180 : Nat
  f181 : Nat
  f182 : Nat
  f183 : Nat
  f184 : Nat
  f185 : Nat
  f186 : Nat
  f187 : Nat
  f188 : Nat
  f189 : Nat
  f190 : Nat
  f191 : Nat
  f192 : Nat
  f193 : Nat
  f194 : Nat
  f195 : Nat
  f196 : Nat
  f197 : Nat
  f198 : Nat
  f199 : Nat
  f200 : Nat
  f201 : Nat
  f202 : Nat
  f203 : Nat
  f204 : Nat
  f205 : Nat
  f206 : Nat
  f207 : Nat
  f208 : Nat
  f209 : Nat
  f210 : Nat
  f211 : Nat
  f212 : Nat
  f213 : Nat
  f214 : Nat
  f215 : Nat
  f216 : Nat
  f217 : Nat
  f218 : Nat
  f219 : Nat
  f220 : Nat
  f221 : Nat
  f222 : Nat
  f223 : Nat
  f224 : Nat
  f225 : Nat
  f226 : Nat
  f227 : Nat
  f228 : Nat
  f229 : Nat
  f230 : Nat
  f231 : Nat
  f232 : Nat
  f233 : Nat
  f234 : Nat
  f235 : Nat
  f236 : Nat
  f237 : Nat
  f238 : Nat
  f239 : Nat
  f240 : Nat
  f241 : Nat
  f242 : Nat
  f243 : Nat
  f244 : Nat
  f245 : Nat
  f246 : Nat
  f247 : Nat
  f248 : Nat
  f249 : Nat
  f250 : Nat
  f251 : Nat
  f252 : Nat
  f253 : Nat
  f254 : Nat
  f255 : Nat
  deriving Repr

def wide255_field0 : CCtx Wide255 Nat :=
  cctx h => Wide255.mk h 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0

def wide255_field254 : CCtx Wide255 Nat :=
  cctx h => Wide255.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 h

def wide256_field0 : CCtx Wide256 Nat :=
  cctx h => Wide256.mk h 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0

def wide256_field253 : CCtx Wide256 Nat :=
  cctx h => Wide256.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 h 0 0

def wide256_field254 : CCtx Wide256 Nat :=
  cctx h => Wide256.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 h 0

def wide256_field255 : CCtx Wide256 Nat :=
  cctx h => Wide256.mk 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 h

def check_wide255_field0 : IO Unit := do
  let exclusive := wide255_field0 ++. 1
  let shared := testShareApply wide255_field0 1
  let composed := (wide255_field0 ++ (CCtx.empty : CCtx Nat Nat)) ++. 2
  let sharedCompose := testShareCompose wide255_field0 (CCtx.empty : CCtx Nat Nat) ++. 2
  assertEq "wide255_field0-exclusive-hole" exclusive.f000 1
  assertEq "wide255_field0-shared-hole" shared.f000 1
  assertEq "wide255_field0-compose-hole" composed.f000 2
  assertEq "wide255_field0-shared-compose-hole" sharedCompose.f000 2
  assertEq "wide255_field0-exclusive-other" exclusive.f001 0
  assertEq "wide255_field0-shared-other" shared.f001 0

def check_wide255_field254 : IO Unit := do
  let exclusive := wide255_field254 ++. 1
  let shared := testShareApply wide255_field254 1
  let composed := (wide255_field254 ++ (CCtx.empty : CCtx Nat Nat)) ++. 2
  let sharedCompose := testShareCompose wide255_field254 (CCtx.empty : CCtx Nat Nat) ++. 2
  assertEq "wide255_field254-exclusive-hole" exclusive.f254 1
  assertEq "wide255_field254-shared-hole" shared.f254 1
  assertEq "wide255_field254-compose-hole" composed.f254 2
  assertEq "wide255_field254-shared-compose-hole" sharedCompose.f254 2
  assertEq "wide255_field254-exclusive-other" exclusive.f000 0
  assertEq "wide255_field254-shared-other" shared.f000 0

def check_wide256_field0 : IO Unit := do
  let exclusive := wide256_field0 ++. 1
  let shared := testShareApply wide256_field0 1
  let composed := (wide256_field0 ++ (CCtx.empty : CCtx Nat Nat)) ++. 2
  let sharedCompose := testShareCompose wide256_field0 (CCtx.empty : CCtx Nat Nat) ++. 2
  assertEq "wide256_field0-exclusive-hole" exclusive.f000 1
  assertEq "wide256_field0-shared-hole" shared.f000 1
  assertEq "wide256_field0-compose-hole" composed.f000 2
  assertEq "wide256_field0-shared-compose-hole" sharedCompose.f000 2
  assertEq "wide256_field0-exclusive-other" exclusive.f001 0
  assertEq "wide256_field0-shared-other" shared.f001 0

def check_wide256_field253 : IO Unit := do
  let exclusive := wide256_field253 ++. 1
  let shared := testShareApply wide256_field253 1
  let composed := (wide256_field253 ++ (CCtx.empty : CCtx Nat Nat)) ++. 2
  let sharedCompose := testShareCompose wide256_field253 (CCtx.empty : CCtx Nat Nat) ++. 2
  assertEq "wide256_field253-exclusive-hole" exclusive.f253 1
  assertEq "wide256_field253-shared-hole" shared.f253 1
  assertEq "wide256_field253-compose-hole" composed.f253 2
  assertEq "wide256_field253-shared-compose-hole" sharedCompose.f253 2
  assertEq "wide256_field253-exclusive-other" exclusive.f000 0
  assertEq "wide256_field253-shared-other" shared.f000 0

def check_wide256_field254 : IO Unit := do
  let exclusive := wide256_field254 ++. 1
  let shared := testShareApply wide256_field254 1
  let composed := (wide256_field254 ++ (CCtx.empty : CCtx Nat Nat)) ++. 2
  let sharedCompose := testShareCompose wide256_field254 (CCtx.empty : CCtx Nat Nat) ++. 2
  assertEq "wide256_field254-exclusive-hole" exclusive.f254 1
  assertEq "wide256_field254-shared-hole" shared.f254 1
  assertEq "wide256_field254-compose-hole" composed.f254 2
  assertEq "wide256_field254-shared-compose-hole" sharedCompose.f254 2
  assertEq "wide256_field254-exclusive-other" exclusive.f000 0
  assertEq "wide256_field254-shared-other" shared.f000 0

def check_wide256_field255 : IO Unit := do
  let exclusive := wide256_field255 ++. 1
  let shared := testShareApply wide256_field255 1
  let composed := (wide256_field255 ++ (CCtx.empty : CCtx Nat Nat)) ++. 2
  let sharedCompose := testShareCompose wide256_field255 (CCtx.empty : CCtx Nat Nat) ++. 2
  assertEq "wide256_field255-exclusive-hole" exclusive.f255 1
  assertEq "wide256_field255-shared-hole" shared.f255 1
  assertEq "wide256_field255-compose-hole" composed.f255 2
  assertEq "wide256_field255-shared-compose-hole" sharedCompose.f255 2
  assertEq "wide256_field255-exclusive-other" exclusive.f000 0
  assertEq "wide256_field255-shared-other" shared.f000 0

public def runTests : IO Unit := do
  check_wide255_field0
  check_wide255_field254
  check_wide256_field0
  check_wide256_field253
  check_wide256_field254
  check_wide256_field255

end CCtx.Examples.Spill
