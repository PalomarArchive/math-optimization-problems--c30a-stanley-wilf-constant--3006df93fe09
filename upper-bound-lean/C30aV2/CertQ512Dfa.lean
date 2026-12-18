module

@[expose] public section

namespace Av1324C30aUB

def certQ512D0Packed : Nat := 0xfffffffefefcfbfafdfbf9fafaf8f8f8f7f7f6f6f5f4f3f2f5f5f1f3f1f1f0f0efefeeedecedeceaeeecebeaeaeae9e8e7e7e7e7e6e4e2e2e6e5e3e2e1e3e0e0dfdfdfdededcdbdadddbd9dadad8d8d8d7d7d6d6d5d4d3d2d5d5d1d3d1d1d0d0cfcfcecdcccdcccacecccbcacacac9c8c7c7c7c7c6c4c2c2c6c5c3c2c1c3c0c0bfbfbfbebebcbbbabdbbb9babab8b8b8b7b7b6b6b5b4b3b2b5b5b1b3b1b1b0b0afafaeadacadacaaaeacabaaaaaaa9a8a7a7a7a7a6a4a2a2a6a5a3a2a1a3a0a09f9f9f9e9e9c9b9a9d9b999a9a989898979796969594939295959193919190908f8f8e8d8c8d8c8a8e8c8b8a8a8a8988878787878684828286858382818380807f7f7f7e7e7c7b7a7d7b797a7a787878777776767574737275757173717170706f6f6e6d6c6d6c6a6e6c6b6a6a6a6968676767676664626266656362616360605f5f5f5e5e5c5b5a5d5b595a5a585858575756565554535255555153515150504f4f4e4d4c4d4c4a4e4c4b4a4a4a4948474747474644424246454342414340403f3f3f3e3e3c3b3a3d3b393a3a383838373736363534333235353133313130302f2f2e2d2c2d2c2a2e2c2b2a2a2a2928272727272624222226252322212320201f1f1f1e1e1c1b1a1d1b191a1a181818171716161514131215151113111110100f0f0e0d0c0d0c0a0e0c0b0a0a0a090807070707060402020605030201030000

def certQ512HeadBit (q : Nat) : Bool := Nat.ble 256 q

def certQ512Delta (b : Bool) (q : Nat) : Nat :=
  (match b with | true => 256 | false => 0) + ((certQ512D0Packed >>> (8 * q)) % 256)

def certQ512PreBlk0 (q : Nat) : List Nat :=
  (match Nat.blt q 32 with
  | true => (match Nat.blt q 16 with
    | true => (match Nat.blt q 8 with
      | true => (match Nat.blt q 4 with
        | true => (match Nat.blt q 2 with | true => (match Nat.blt q 1 with | true => [0, 1] | false => [3]) | false => (match Nat.blt q 3 with | true => [4, 8, 9] | false => [2, 5]))
        | false => (match Nat.blt q 6 with | true => (match Nat.blt q 5 with | true => [10] | false => [6]) | false => (match Nat.blt q 7 with | true => [7, 11] | false => [12, 13, 14, 15])))
      | false => (match Nat.blt q 12 with
        | true => (match Nat.blt q 10 with | true => (match Nat.blt q 9 with | true => [16] | false => [17]) | false => (match Nat.blt q 11 with | true => [18, 19, 20, 24] | false => [21]))
        | false => (match Nat.blt q 14 with | true => (match Nat.blt q 13 with | true => [22, 25, 27] | false => [26, 28]) | false => (match Nat.blt q 15 with | true => [23, 29] | false => [30, 31]))))
    | false => (match Nat.blt q 24 with
      | true => (match Nat.blt q 20 with
        | true => (match Nat.blt q 18 with | true => (match Nat.blt q 17 with | true => [32, 33] | false => [34, 35, 37]) | false => (match Nat.blt q 19 with | true => [40] | false => [36, 41]))
        | false => (match Nat.blt q 22 with | true => (match Nat.blt q 21 with | true => [42] | false => [38, 39, 43]) | false => (match Nat.blt q 23 with | true => [44, 45] | false => [46, 47])))
      | false => (match Nat.blt q 28 with
        | true => (match Nat.blt q 26 with | true => (match Nat.blt q 25 with | true => [48, 49, 50] | false => [53]) | false => (match Nat.blt q 27 with | true => [51, 52, 56] | false => [54, 57]))
        | false => (match Nat.blt q 30 with | true => (match Nat.blt q 29 with | true => [58] | false => [55]) | false => (match Nat.blt q 31 with | true => [59, 60] | false => [61, 62, 63])))))
  | false => (match Nat.blt q 48 with
    | true => (match Nat.blt q 40 with
      | true => (match Nat.blt q 36 with
        | true => (match Nat.blt q 34 with | true => (match Nat.blt q 33 with | true => [64, 65] | false => [67]) | false => (match Nat.blt q 35 with | true => [68, 72, 73] | false => [66, 69]))
        | false => (match Nat.blt q 38 with | true => (match Nat.blt q 37 with | true => [74] | false => [70]) | false => (match Nat.blt q 39 with | true => [71, 75] | false => [76, 77, 78, 79])))
      | false => (match Nat.blt q 44 with
        | true => (match Nat.blt q 42 with | true => (match Nat.blt q 41 with | true => [80] | false => [81]) | false => (match Nat.blt q 43 with | true => [82, 83, 84, 88] | false => [85]))
        | false => (match Nat.blt q 46 with | true => (match Nat.blt q 45 with | true => [86, 89, 91] | false => [90, 92]) | false => (match Nat.blt q 47 with | true => [87, 93] | false => [94, 95]))))
    | false => (match Nat.blt q 56 with
      | true => (match Nat.blt q 52 with
        | true => (match Nat.blt q 50 with | true => (match Nat.blt q 49 with | true => [96, 97] | false => [98, 99, 101]) | false => (match Nat.blt q 51 with | true => [104] | false => [100, 105]))
        | false => (match Nat.blt q 54 with | true => (match Nat.blt q 53 with | true => [106] | false => [102, 103, 107]) | false => (match Nat.blt q 55 with | true => [108, 109] | false => [110, 111])))
      | false => (match Nat.blt q 60 with
        | true => (match Nat.blt q 58 with | true => (match Nat.blt q 57 with | true => [112, 113, 114] | false => [117]) | false => (match Nat.blt q 59 with | true => [115, 116, 120] | false => [118, 121]))
        | false => (match Nat.blt q 62 with | true => (match Nat.blt q 61 with | true => [122] | false => [119]) | false => (match Nat.blt q 63 with | true => [123, 124] | false => [125, 126, 127]))))))

def certQ512PreBlk1 (q : Nat) : List Nat :=
  (match Nat.blt q 96 with
  | true => (match Nat.blt q 80 with
    | true => (match Nat.blt q 72 with
      | true => (match Nat.blt q 68 with
        | true => (match Nat.blt q 66 with | true => (match Nat.blt q 65 with | true => [128, 129] | false => [131]) | false => (match Nat.blt q 67 with | true => [132, 136, 137] | false => [130, 133]))
        | false => (match Nat.blt q 70 with | true => (match Nat.blt q 69 with | true => [138] | false => [134]) | false => (match Nat.blt q 71 with | true => [135, 139] | false => [140, 141, 142, 143])))
      | false => (match Nat.blt q 76 with
        | true => (match Nat.blt q 74 with | true => (match Nat.blt q 73 with | true => [144] | false => [145]) | false => (match Nat.blt q 75 with | true => [146, 147, 148, 152] | false => [149]))
        | false => (match Nat.blt q 78 with | true => (match Nat.blt q 77 with | true => [150, 153, 155] | false => [154, 156]) | false => (match Nat.blt q 79 with | true => [151, 157] | false => [158, 159]))))
    | false => (match Nat.blt q 88 with
      | true => (match Nat.blt q 84 with
        | true => (match Nat.blt q 82 with | true => (match Nat.blt q 81 with | true => [160, 161] | false => [162, 163, 165]) | false => (match Nat.blt q 83 with | true => [168] | false => [164, 169]))
        | false => (match Nat.blt q 86 with | true => (match Nat.blt q 85 with | true => [170] | false => [166, 167, 171]) | false => (match Nat.blt q 87 with | true => [172, 173] | false => [174, 175])))
      | false => (match Nat.blt q 92 with
        | true => (match Nat.blt q 90 with | true => (match Nat.blt q 89 with | true => [176, 177, 178] | false => [181]) | false => (match Nat.blt q 91 with | true => [179, 180, 184] | false => [182, 185]))
        | false => (match Nat.blt q 94 with | true => (match Nat.blt q 93 with | true => [186] | false => [183]) | false => (match Nat.blt q 95 with | true => [187, 188] | false => [189, 190, 191])))))
  | false => (match Nat.blt q 112 with
    | true => (match Nat.blt q 104 with
      | true => (match Nat.blt q 100 with
        | true => (match Nat.blt q 98 with | true => (match Nat.blt q 97 with | true => [192, 193] | false => [195]) | false => (match Nat.blt q 99 with | true => [196, 200, 201] | false => [194, 197]))
        | false => (match Nat.blt q 102 with | true => (match Nat.blt q 101 with | true => [202] | false => [198]) | false => (match Nat.blt q 103 with | true => [199, 203] | false => [204, 205, 206, 207])))
      | false => (match Nat.blt q 108 with
        | true => (match Nat.blt q 106 with | true => (match Nat.blt q 105 with | true => [208] | false => [209]) | false => (match Nat.blt q 107 with | true => [210, 211, 212, 216] | false => [213]))
        | false => (match Nat.blt q 110 with | true => (match Nat.blt q 109 with | true => [214, 217, 219] | false => [218, 220]) | false => (match Nat.blt q 111 with | true => [215, 221] | false => [222, 223]))))
    | false => (match Nat.blt q 120 with
      | true => (match Nat.blt q 116 with
        | true => (match Nat.blt q 114 with | true => (match Nat.blt q 113 with | true => [224, 225] | false => [226, 227, 229]) | false => (match Nat.blt q 115 with | true => [232] | false => [228, 233]))
        | false => (match Nat.blt q 118 with | true => (match Nat.blt q 117 with | true => [234] | false => [230, 231, 235]) | false => (match Nat.blt q 119 with | true => [236, 237] | false => [238, 239])))
      | false => (match Nat.blt q 124 with
        | true => (match Nat.blt q 122 with | true => (match Nat.blt q 121 with | true => [240, 241, 242] | false => [245]) | false => (match Nat.blt q 123 with | true => [243, 244, 248] | false => [246, 249]))
        | false => (match Nat.blt q 126 with | true => (match Nat.blt q 125 with | true => [250] | false => [247]) | false => (match Nat.blt q 127 with | true => [251, 252] | false => [253, 254, 255]))))))

def certQ512PreBlk2 (q : Nat) : List Nat :=
  (match Nat.blt q 160 with
  | true => (match Nat.blt q 144 with
    | true => (match Nat.blt q 136 with
      | true => (match Nat.blt q 132 with
        | true => (match Nat.blt q 130 with | true => (match Nat.blt q 129 with | true => [256, 257] | false => [259]) | false => (match Nat.blt q 131 with | true => [260, 264, 265] | false => [258, 261]))
        | false => (match Nat.blt q 134 with | true => (match Nat.blt q 133 with | true => [266] | false => [262]) | false => (match Nat.blt q 135 with | true => [263, 267] | false => [268, 269, 270, 271])))
      | false => (match Nat.blt q 140 with
        | true => (match Nat.blt q 138 with | true => (match Nat.blt q 137 with | true => [272] | false => [273]) | false => (match Nat.blt q 139 with | true => [274, 275, 276, 280] | false => [277]))
        | false => (match Nat.blt q 142 with | true => (match Nat.blt q 141 with | true => [278, 281, 283] | false => [282, 284]) | false => (match Nat.blt q 143 with | true => [279, 285] | false => [286, 287]))))
    | false => (match Nat.blt q 152 with
      | true => (match Nat.blt q 148 with
        | true => (match Nat.blt q 146 with | true => (match Nat.blt q 145 with | true => [288, 289] | false => [290, 291, 293]) | false => (match Nat.blt q 147 with | true => [296] | false => [292, 297]))
        | false => (match Nat.blt q 150 with | true => (match Nat.blt q 149 with | true => [298] | false => [294, 295, 299]) | false => (match Nat.blt q 151 with | true => [300, 301] | false => [302, 303])))
      | false => (match Nat.blt q 156 with
        | true => (match Nat.blt q 154 with | true => (match Nat.blt q 153 with | true => [304, 305, 306] | false => [309]) | false => (match Nat.blt q 155 with | true => [307, 308, 312] | false => [310, 313]))
        | false => (match Nat.blt q 158 with | true => (match Nat.blt q 157 with | true => [314] | false => [311]) | false => (match Nat.blt q 159 with | true => [315, 316] | false => [317, 318, 319])))))
  | false => (match Nat.blt q 176 with
    | true => (match Nat.blt q 168 with
      | true => (match Nat.blt q 164 with
        | true => (match Nat.blt q 162 with | true => (match Nat.blt q 161 with | true => [320, 321] | false => [323]) | false => (match Nat.blt q 163 with | true => [324, 328, 329] | false => [322, 325]))
        | false => (match Nat.blt q 166 with | true => (match Nat.blt q 165 with | true => [330] | false => [326]) | false => (match Nat.blt q 167 with | true => [327, 331] | false => [332, 333, 334, 335])))
      | false => (match Nat.blt q 172 with
        | true => (match Nat.blt q 170 with | true => (match Nat.blt q 169 with | true => [336] | false => [337]) | false => (match Nat.blt q 171 with | true => [338, 339, 340, 344] | false => [341]))
        | false => (match Nat.blt q 174 with | true => (match Nat.blt q 173 with | true => [342, 345, 347] | false => [346, 348]) | false => (match Nat.blt q 175 with | true => [343, 349] | false => [350, 351]))))
    | false => (match Nat.blt q 184 with
      | true => (match Nat.blt q 180 with
        | true => (match Nat.blt q 178 with | true => (match Nat.blt q 177 with | true => [352, 353] | false => [354, 355, 357]) | false => (match Nat.blt q 179 with | true => [360] | false => [356, 361]))
        | false => (match Nat.blt q 182 with | true => (match Nat.blt q 181 with | true => [362] | false => [358, 359, 363]) | false => (match Nat.blt q 183 with | true => [364, 365] | false => [366, 367])))
      | false => (match Nat.blt q 188 with
        | true => (match Nat.blt q 186 with | true => (match Nat.blt q 185 with | true => [368, 369, 370] | false => [373]) | false => (match Nat.blt q 187 with | true => [371, 372, 376] | false => [374, 377]))
        | false => (match Nat.blt q 190 with | true => (match Nat.blt q 189 with | true => [378] | false => [375]) | false => (match Nat.blt q 191 with | true => [379, 380] | false => [381, 382, 383]))))))

def certQ512PreBlk3 (q : Nat) : List Nat :=
  (match Nat.blt q 224 with
  | true => (match Nat.blt q 208 with
    | true => (match Nat.blt q 200 with
      | true => (match Nat.blt q 196 with
        | true => (match Nat.blt q 194 with | true => (match Nat.blt q 193 with | true => [384, 385] | false => [387]) | false => (match Nat.blt q 195 with | true => [388, 392, 393] | false => [386, 389]))
        | false => (match Nat.blt q 198 with | true => (match Nat.blt q 197 with | true => [394] | false => [390]) | false => (match Nat.blt q 199 with | true => [391, 395] | false => [396, 397, 398, 399])))
      | false => (match Nat.blt q 204 with
        | true => (match Nat.blt q 202 with | true => (match Nat.blt q 201 with | true => [400] | false => [401]) | false => (match Nat.blt q 203 with | true => [402, 403, 404, 408] | false => [405]))
        | false => (match Nat.blt q 206 with | true => (match Nat.blt q 205 with | true => [406, 409, 411] | false => [410, 412]) | false => (match Nat.blt q 207 with | true => [407, 413] | false => [414, 415]))))
    | false => (match Nat.blt q 216 with
      | true => (match Nat.blt q 212 with
        | true => (match Nat.blt q 210 with | true => (match Nat.blt q 209 with | true => [416, 417] | false => [418, 419, 421]) | false => (match Nat.blt q 211 with | true => [424] | false => [420, 425]))
        | false => (match Nat.blt q 214 with | true => (match Nat.blt q 213 with | true => [426] | false => [422, 423, 427]) | false => (match Nat.blt q 215 with | true => [428, 429] | false => [430, 431])))
      | false => (match Nat.blt q 220 with
        | true => (match Nat.blt q 218 with | true => (match Nat.blt q 217 with | true => [432, 433, 434] | false => [437]) | false => (match Nat.blt q 219 with | true => [435, 436, 440] | false => [438, 441]))
        | false => (match Nat.blt q 222 with | true => (match Nat.blt q 221 with | true => [442] | false => [439]) | false => (match Nat.blt q 223 with | true => [443, 444] | false => [445, 446, 447])))))
  | false => (match Nat.blt q 240 with
    | true => (match Nat.blt q 232 with
      | true => (match Nat.blt q 228 with
        | true => (match Nat.blt q 226 with | true => (match Nat.blt q 225 with | true => [448, 449] | false => [451]) | false => (match Nat.blt q 227 with | true => [452, 456, 457] | false => [450, 453]))
        | false => (match Nat.blt q 230 with | true => (match Nat.blt q 229 with | true => [458] | false => [454]) | false => (match Nat.blt q 231 with | true => [455, 459] | false => [460, 461, 462, 463])))
      | false => (match Nat.blt q 236 with
        | true => (match Nat.blt q 234 with | true => (match Nat.blt q 233 with | true => [464] | false => [465]) | false => (match Nat.blt q 235 with | true => [466, 467, 468, 472] | false => [469]))
        | false => (match Nat.blt q 238 with | true => (match Nat.blt q 237 with | true => [470, 473, 475] | false => [474, 476]) | false => (match Nat.blt q 239 with | true => [471, 477] | false => [478, 479]))))
    | false => (match Nat.blt q 248 with
      | true => (match Nat.blt q 244 with
        | true => (match Nat.blt q 242 with | true => (match Nat.blt q 241 with | true => [480, 481] | false => [482, 483, 485]) | false => (match Nat.blt q 243 with | true => [488] | false => [484, 489]))
        | false => (match Nat.blt q 246 with | true => (match Nat.blt q 245 with | true => [490] | false => [486, 487, 491]) | false => (match Nat.blt q 247 with | true => [492, 493] | false => [494, 495])))
      | false => (match Nat.blt q 252 with
        | true => (match Nat.blt q 250 with | true => (match Nat.blt q 249 with | true => [496, 497, 498] | false => [501]) | false => (match Nat.blt q 251 with | true => [499, 500, 504] | false => [502, 505]))
        | false => (match Nat.blt q 254 with | true => (match Nat.blt q 253 with | true => [506] | false => [503]) | false => (match Nat.blt q 255 with | true => [507, 508] | false => [509, 510, 511]))))))

def certQ512PreBlk4 (q : Nat) : List Nat :=
  (match Nat.blt q 288 with
  | true => (match Nat.blt q 272 with
    | true => (match Nat.blt q 264 with
      | true => (match Nat.blt q 260 with
        | true => (match Nat.blt q 258 with | true => (match Nat.blt q 257 with | true => [0, 1] | false => [3]) | false => (match Nat.blt q 259 with | true => [4, 8, 9] | false => [2, 5]))
        | false => (match Nat.blt q 262 with | true => (match Nat.blt q 261 with | true => [10] | false => [6]) | false => (match Nat.blt q 263 with | true => [7, 11] | false => [12, 13, 14, 15])))
      | false => (match Nat.blt q 268 with
        | true => (match Nat.blt q 266 with | true => (match Nat.blt q 265 with | true => [16] | false => [17]) | false => (match Nat.blt q 267 with | true => [18, 19, 20, 24] | false => [21]))
        | false => (match Nat.blt q 270 with | true => (match Nat.blt q 269 with | true => [22, 25, 27] | false => [26, 28]) | false => (match Nat.blt q 271 with | true => [23, 29] | false => [30, 31]))))
    | false => (match Nat.blt q 280 with
      | true => (match Nat.blt q 276 with
        | true => (match Nat.blt q 274 with | true => (match Nat.blt q 273 with | true => [32, 33] | false => [34, 35, 37]) | false => (match Nat.blt q 275 with | true => [40] | false => [36, 41]))
        | false => (match Nat.blt q 278 with | true => (match Nat.blt q 277 with | true => [42] | false => [38, 39, 43]) | false => (match Nat.blt q 279 with | true => [44, 45] | false => [46, 47])))
      | false => (match Nat.blt q 284 with
        | true => (match Nat.blt q 282 with | true => (match Nat.blt q 281 with | true => [48, 49, 50] | false => [53]) | false => (match Nat.blt q 283 with | true => [51, 52, 56] | false => [54, 57]))
        | false => (match Nat.blt q 286 with | true => (match Nat.blt q 285 with | true => [58] | false => [55]) | false => (match Nat.blt q 287 with | true => [59, 60] | false => [61, 62, 63])))))
  | false => (match Nat.blt q 304 with
    | true => (match Nat.blt q 296 with
      | true => (match Nat.blt q 292 with
        | true => (match Nat.blt q 290 with | true => (match Nat.blt q 289 with | true => [64, 65] | false => [67]) | false => (match Nat.blt q 291 with | true => [68, 72, 73] | false => [66, 69]))
        | false => (match Nat.blt q 294 with | true => (match Nat.blt q 293 with | true => [74] | false => [70]) | false => (match Nat.blt q 295 with | true => [71, 75] | false => [76, 77, 78, 79])))
      | false => (match Nat.blt q 300 with
        | true => (match Nat.blt q 298 with | true => (match Nat.blt q 297 with | true => [80] | false => [81]) | false => (match Nat.blt q 299 with | true => [82, 83, 84, 88] | false => [85]))
        | false => (match Nat.blt q 302 with | true => (match Nat.blt q 301 with | true => [86, 89, 91] | false => [90, 92]) | false => (match Nat.blt q 303 with | true => [87, 93] | false => [94, 95]))))
    | false => (match Nat.blt q 312 with
      | true => (match Nat.blt q 308 with
        | true => (match Nat.blt q 306 with | true => (match Nat.blt q 305 with | true => [96, 97] | false => [98, 99, 101]) | false => (match Nat.blt q 307 with | true => [104] | false => [100, 105]))
        | false => (match Nat.blt q 310 with | true => (match Nat.blt q 309 with | true => [106] | false => [102, 103, 107]) | false => (match Nat.blt q 311 with | true => [108, 109] | false => [110, 111])))
      | false => (match Nat.blt q 316 with
        | true => (match Nat.blt q 314 with | true => (match Nat.blt q 313 with | true => [112, 113, 114] | false => [117]) | false => (match Nat.blt q 315 with | true => [115, 116, 120] | false => [118, 121]))
        | false => (match Nat.blt q 318 with | true => (match Nat.blt q 317 with | true => [122] | false => [119]) | false => (match Nat.blt q 319 with | true => [123, 124] | false => [125, 126, 127]))))))

def certQ512PreBlk5 (q : Nat) : List Nat :=
  (match Nat.blt q 352 with
  | true => (match Nat.blt q 336 with
    | true => (match Nat.blt q 328 with
      | true => (match Nat.blt q 324 with
        | true => (match Nat.blt q 322 with | true => (match Nat.blt q 321 with | true => [128, 129] | false => [131]) | false => (match Nat.blt q 323 with | true => [132, 136, 137] | false => [130, 133]))
        | false => (match Nat.blt q 326 with | true => (match Nat.blt q 325 with | true => [138] | false => [134]) | false => (match Nat.blt q 327 with | true => [135, 139] | false => [140, 141, 142, 143])))
      | false => (match Nat.blt q 332 with
        | true => (match Nat.blt q 330 with | true => (match Nat.blt q 329 with | true => [144] | false => [145]) | false => (match Nat.blt q 331 with | true => [146, 147, 148, 152] | false => [149]))
        | false => (match Nat.blt q 334 with | true => (match Nat.blt q 333 with | true => [150, 153, 155] | false => [154, 156]) | false => (match Nat.blt q 335 with | true => [151, 157] | false => [158, 159]))))
    | false => (match Nat.blt q 344 with
      | true => (match Nat.blt q 340 with
        | true => (match Nat.blt q 338 with | true => (match Nat.blt q 337 with | true => [160, 161] | false => [162, 163, 165]) | false => (match Nat.blt q 339 with | true => [168] | false => [164, 169]))
        | false => (match Nat.blt q 342 with | true => (match Nat.blt q 341 with | true => [170] | false => [166, 167, 171]) | false => (match Nat.blt q 343 with | true => [172, 173] | false => [174, 175])))
      | false => (match Nat.blt q 348 with
        | true => (match Nat.blt q 346 with | true => (match Nat.blt q 345 with | true => [176, 177, 178] | false => [181]) | false => (match Nat.blt q 347 with | true => [179, 180, 184] | false => [182, 185]))
        | false => (match Nat.blt q 350 with | true => (match Nat.blt q 349 with | true => [186] | false => [183]) | false => (match Nat.blt q 351 with | true => [187, 188] | false => [189, 190, 191])))))
  | false => (match Nat.blt q 368 with
    | true => (match Nat.blt q 360 with
      | true => (match Nat.blt q 356 with
        | true => (match Nat.blt q 354 with | true => (match Nat.blt q 353 with | true => [192, 193] | false => [195]) | false => (match Nat.blt q 355 with | true => [196, 200, 201] | false => [194, 197]))
        | false => (match Nat.blt q 358 with | true => (match Nat.blt q 357 with | true => [202] | false => [198]) | false => (match Nat.blt q 359 with | true => [199, 203] | false => [204, 205, 206, 207])))
      | false => (match Nat.blt q 364 with
        | true => (match Nat.blt q 362 with | true => (match Nat.blt q 361 with | true => [208] | false => [209]) | false => (match Nat.blt q 363 with | true => [210, 211, 212, 216] | false => [213]))
        | false => (match Nat.blt q 366 with | true => (match Nat.blt q 365 with | true => [214, 217, 219] | false => [218, 220]) | false => (match Nat.blt q 367 with | true => [215, 221] | false => [222, 223]))))
    | false => (match Nat.blt q 376 with
      | true => (match Nat.blt q 372 with
        | true => (match Nat.blt q 370 with | true => (match Nat.blt q 369 with | true => [224, 225] | false => [226, 227, 229]) | false => (match Nat.blt q 371 with | true => [232] | false => [228, 233]))
        | false => (match Nat.blt q 374 with | true => (match Nat.blt q 373 with | true => [234] | false => [230, 231, 235]) | false => (match Nat.blt q 375 with | true => [236, 237] | false => [238, 239])))
      | false => (match Nat.blt q 380 with
        | true => (match Nat.blt q 378 with | true => (match Nat.blt q 377 with | true => [240, 241, 242] | false => [245]) | false => (match Nat.blt q 379 with | true => [243, 244, 248] | false => [246, 249]))
        | false => (match Nat.blt q 382 with | true => (match Nat.blt q 381 with | true => [250] | false => [247]) | false => (match Nat.blt q 383 with | true => [251, 252] | false => [253, 254, 255]))))))

def certQ512PreBlk6 (q : Nat) : List Nat :=
  (match Nat.blt q 416 with
  | true => (match Nat.blt q 400 with
    | true => (match Nat.blt q 392 with
      | true => (match Nat.blt q 388 with
        | true => (match Nat.blt q 386 with | true => (match Nat.blt q 385 with | true => [256, 257] | false => [259]) | false => (match Nat.blt q 387 with | true => [260, 264, 265] | false => [258, 261]))
        | false => (match Nat.blt q 390 with | true => (match Nat.blt q 389 with | true => [266] | false => [262]) | false => (match Nat.blt q 391 with | true => [263, 267] | false => [268, 269, 270, 271])))
      | false => (match Nat.blt q 396 with
        | true => (match Nat.blt q 394 with | true => (match Nat.blt q 393 with | true => [272] | false => [273]) | false => (match Nat.blt q 395 with | true => [274, 275, 276, 280] | false => [277]))
        | false => (match Nat.blt q 398 with | true => (match Nat.blt q 397 with | true => [278, 281, 283] | false => [282, 284]) | false => (match Nat.blt q 399 with | true => [279, 285] | false => [286, 287]))))
    | false => (match Nat.blt q 408 with
      | true => (match Nat.blt q 404 with
        | true => (match Nat.blt q 402 with | true => (match Nat.blt q 401 with | true => [288, 289] | false => [290, 291, 293]) | false => (match Nat.blt q 403 with | true => [296] | false => [292, 297]))
        | false => (match Nat.blt q 406 with | true => (match Nat.blt q 405 with | true => [298] | false => [294, 295, 299]) | false => (match Nat.blt q 407 with | true => [300, 301] | false => [302, 303])))
      | false => (match Nat.blt q 412 with
        | true => (match Nat.blt q 410 with | true => (match Nat.blt q 409 with | true => [304, 305, 306] | false => [309]) | false => (match Nat.blt q 411 with | true => [307, 308, 312] | false => [310, 313]))
        | false => (match Nat.blt q 414 with | true => (match Nat.blt q 413 with | true => [314] | false => [311]) | false => (match Nat.blt q 415 with | true => [315, 316] | false => [317, 318, 319])))))
  | false => (match Nat.blt q 432 with
    | true => (match Nat.blt q 424 with
      | true => (match Nat.blt q 420 with
        | true => (match Nat.blt q 418 with | true => (match Nat.blt q 417 with | true => [320, 321] | false => [323]) | false => (match Nat.blt q 419 with | true => [324, 328, 329] | false => [322, 325]))
        | false => (match Nat.blt q 422 with | true => (match Nat.blt q 421 with | true => [330] | false => [326]) | false => (match Nat.blt q 423 with | true => [327, 331] | false => [332, 333, 334, 335])))
      | false => (match Nat.blt q 428 with
        | true => (match Nat.blt q 426 with | true => (match Nat.blt q 425 with | true => [336] | false => [337]) | false => (match Nat.blt q 427 with | true => [338, 339, 340, 344] | false => [341]))
        | false => (match Nat.blt q 430 with | true => (match Nat.blt q 429 with | true => [342, 345, 347] | false => [346, 348]) | false => (match Nat.blt q 431 with | true => [343, 349] | false => [350, 351]))))
    | false => (match Nat.blt q 440 with
      | true => (match Nat.blt q 436 with
        | true => (match Nat.blt q 434 with | true => (match Nat.blt q 433 with | true => [352, 353] | false => [354, 355, 357]) | false => (match Nat.blt q 435 with | true => [360] | false => [356, 361]))
        | false => (match Nat.blt q 438 with | true => (match Nat.blt q 437 with | true => [362] | false => [358, 359, 363]) | false => (match Nat.blt q 439 with | true => [364, 365] | false => [366, 367])))
      | false => (match Nat.blt q 444 with
        | true => (match Nat.blt q 442 with | true => (match Nat.blt q 441 with | true => [368, 369, 370] | false => [373]) | false => (match Nat.blt q 443 with | true => [371, 372, 376] | false => [374, 377]))
        | false => (match Nat.blt q 446 with | true => (match Nat.blt q 445 with | true => [378] | false => [375]) | false => (match Nat.blt q 447 with | true => [379, 380] | false => [381, 382, 383]))))))

def certQ512PreBlk7 (q : Nat) : List Nat :=
  (match Nat.blt q 480 with
  | true => (match Nat.blt q 464 with
    | true => (match Nat.blt q 456 with
      | true => (match Nat.blt q 452 with
        | true => (match Nat.blt q 450 with | true => (match Nat.blt q 449 with | true => [384, 385] | false => [387]) | false => (match Nat.blt q 451 with | true => [388, 392, 393] | false => [386, 389]))
        | false => (match Nat.blt q 454 with | true => (match Nat.blt q 453 with | true => [394] | false => [390]) | false => (match Nat.blt q 455 with | true => [391, 395] | false => [396, 397, 398, 399])))
      | false => (match Nat.blt q 460 with
        | true => (match Nat.blt q 458 with | true => (match Nat.blt q 457 with | true => [400] | false => [401]) | false => (match Nat.blt q 459 with | true => [402, 403, 404, 408] | false => [405]))
        | false => (match Nat.blt q 462 with | true => (match Nat.blt q 461 with | true => [406, 409, 411] | false => [410, 412]) | false => (match Nat.blt q 463 with | true => [407, 413] | false => [414, 415]))))
    | false => (match Nat.blt q 472 with
      | true => (match Nat.blt q 468 with
        | true => (match Nat.blt q 466 with | true => (match Nat.blt q 465 with | true => [416, 417] | false => [418, 419, 421]) | false => (match Nat.blt q 467 with | true => [424] | false => [420, 425]))
        | false => (match Nat.blt q 470 with | true => (match Nat.blt q 469 with | true => [426] | false => [422, 423, 427]) | false => (match Nat.blt q 471 with | true => [428, 429] | false => [430, 431])))
      | false => (match Nat.blt q 476 with
        | true => (match Nat.blt q 474 with | true => (match Nat.blt q 473 with | true => [432, 433, 434] | false => [437]) | false => (match Nat.blt q 475 with | true => [435, 436, 440] | false => [438, 441]))
        | false => (match Nat.blt q 478 with | true => (match Nat.blt q 477 with | true => [442] | false => [439]) | false => (match Nat.blt q 479 with | true => [443, 444] | false => [445, 446, 447])))))
  | false => (match Nat.blt q 496 with
    | true => (match Nat.blt q 488 with
      | true => (match Nat.blt q 484 with
        | true => (match Nat.blt q 482 with | true => (match Nat.blt q 481 with | true => [448, 449] | false => [451]) | false => (match Nat.blt q 483 with | true => [452, 456, 457] | false => [450, 453]))
        | false => (match Nat.blt q 486 with | true => (match Nat.blt q 485 with | true => [458] | false => [454]) | false => (match Nat.blt q 487 with | true => [455, 459] | false => [460, 461, 462, 463])))
      | false => (match Nat.blt q 492 with
        | true => (match Nat.blt q 490 with | true => (match Nat.blt q 489 with | true => [464] | false => [465]) | false => (match Nat.blt q 491 with | true => [466, 467, 468, 472] | false => [469]))
        | false => (match Nat.blt q 494 with | true => (match Nat.blt q 493 with | true => [470, 473, 475] | false => [474, 476]) | false => (match Nat.blt q 495 with | true => [471, 477] | false => [478, 479]))))
    | false => (match Nat.blt q 504 with
      | true => (match Nat.blt q 500 with
        | true => (match Nat.blt q 498 with | true => (match Nat.blt q 497 with | true => [480, 481] | false => [482, 483, 485]) | false => (match Nat.blt q 499 with | true => [488] | false => [484, 489]))
        | false => (match Nat.blt q 502 with | true => (match Nat.blt q 501 with | true => [490] | false => [486, 487, 491]) | false => (match Nat.blt q 503 with | true => [492, 493] | false => [494, 495])))
      | false => (match Nat.blt q 508 with
        | true => (match Nat.blt q 506 with | true => (match Nat.blt q 505 with | true => [496, 497, 498] | false => [501]) | false => (match Nat.blt q 507 with | true => [499, 500, 504] | false => [502, 505]))
        | false => (match Nat.blt q 510 with | true => (match Nat.blt q 509 with | true => [506] | false => [503]) | false => (match Nat.blt q 511 with | true => [507, 508] | false => [509, 510, 511]))))))

def certQ512Preds (b : Bool) (q : Nat) : List Nat :=
  match b == Nat.ble 256 q with | true => (match Nat.blt q 256 with | true => (match Nat.blt q 128 with | true => (match Nat.blt q 64 with | true => certQ512PreBlk0 q | false => certQ512PreBlk1 q) | false => (match Nat.blt q 192 with | true => certQ512PreBlk2 q | false => certQ512PreBlk3 q)) | false => (match Nat.blt q 384 with | true => (match Nat.blt q 320 with | true => certQ512PreBlk4 q | false => certQ512PreBlk5 q) | false => (match Nat.blt q 448 with | true => certQ512PreBlk6 q | false => certQ512PreBlk7 q))) | false => []

end Av1324C30aUB
