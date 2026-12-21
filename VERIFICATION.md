# Verification summary (release copy)

| Check | Result |
|---|---|
| Forbidden tokens (`sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque`) in the 89 Lean files | 0 |
| Final build `build_final`: modules with exit code 0 | 89/89 |
| Compiler output (errors or warnings) of the 88 library modules | none |
| `#print axioms` lines within `[propext, Classical.choice, Quot.sound]` (exactly these three: 190; a proper subset or none: 20) | 210/210 |
| Lean files whose SHA-256 equals the hash recorded by the build | 89/89 |
| Internal paths or host names anywhere in the release | 0 |

## Lean sources (15982 lines)

| File | Lines | SHA-256 |
|---|---:|---|
| `lean/PaperIV/Cdq.lean` | 217 | `e9434abf7b15cb0ee9d132faa278f3e9d90db10493cbf86f64652f539d9e6ec4` |
| `lean/PaperIV/H12.lean` | 290 | `20e972df7f2a8eb9003692529170c6f752e34ef6d8b6b98b9beb3d9a67ab53dc` |
| `lean/PaperIV/M9.lean` | 107 | `c94de6052c46df4b3ada6eecb435690a2490ee34fbe56c54e7252207543e2318` |
| `lean/PaperIV/MultilinDefs.lean` | 313 | `06249c4aa231da33a1b016a77826409fecc43136709ad4cc56bbcfdc2f3872db` |
| `lean/PaperIV/Nonvanish.lean` | 149 | `152947fa164a311cfbd65632a8915b6af35e87667ef98d261baffb51de8aa6a6` |
| `lean/PaperIV/RankMinor.lean` | 136 | `9bd96902784af5f1943aa65b639e179c0c5741698793b2d83aa76f45a53dd623` |
| `lean/PaperIV/Rig4A.lean` | 121 | `df0ea65e4e7103bd71271e20eb63de1d92ad5a2b6a17d1925fc74064f1767ee9` |
| `lean/PaperIV/Rig4B.lean` | 133 | `c575d5d0435aa93bbd85e0a98ce5c42afc5ef4aa01550802f7fd4ad78f92a1dc` |
| `lean/PaperIV/Rig4C.lean` | 231 | `a1333be52a3084250b3f126b9d3c800f7b6c404c7c03c98ff2146e270da868d0` |
| `lean/PaperIV/Rig4D.lean` | 319 | `6b68417470f9520b7f2ed85984ac9dc0066b1320a50f5b132eb44df6bae5d1bc` |
| `lean/PaperIV/Rig4Dual.lean` | 152 | `166224bb6c5be4f088363f22186a476e1a38ca5cb986be244c325470ba39be73` |
| `lean/PaperIV/Rig4E.lean` | 145 | `65e8f6d510f2f161ff0cbb128273aeff6f9dce6e430645b3a83cb74bb1f02fdf` |
| `lean/PaperIV/Rig4F.lean` | 229 | `73b1dfb62259d7156a5587d115853256e976a02502500844a5ebfc72f688e4a7` |
| `lean/PaperIV/Rig4Final.lean` | 87 | `a223da9a886903022ac3fa9fa84eca6290537f5a17d74a6b8bbcdf152af07abe` |
| `lean/PaperIV/Rig4Gen.lean` | 140 | `006f410f85bc27e8a3bb904bb0bd85a1e00ed0abfb07ad80d4a0e49e18f74f8e` |
| `lean/PaperIV/Rig4Infra.lean` | 86 | `46a702dc87f91b30977e1b266a52a3b969cbd751f33ea11d5d9b0f652c42c321` |
| `lean/PaperIV/Rig4Lin.lean` | 59 | `c7ff9e9f7a5e6b15695a3239510be7d576f190359fd9045b4ba5fd7507a44801` |
| `lean/PaperIV/Rig4M9.lean` | 144 | `9b46a7aa6ac3f7e4395b9bd45304ac44a97d38b23a3319956eff4b3018e9c801` |
| `lean/PaperIV/Rig4M9a.lean` | 151 | `90089be802afec832c7b68dc24d5b64842ea8ac8d3ad2396282c43d5d05842b1` |
| `lean/PaperIV/Rig4RPQ.lean` | 106 | `f21fd75a7aeef5da9a7d4cdaf8b27c467daebe51544b1960f03ee040c6d91890` |
| `lean/PaperIV/Table2.lean` | 229 | `6293f9437f230285aca9be7c48fc4512e286309501e5c111fe246f1c46eaaad8` |
| `lean/PaperIV/Thm13PR.lean` | 134 | `366f1b1cad14c3a702281b99cc9628c6e7ea9f27dfd62689a38839eedbe4553d` |
| `lean/PaperIV/Thm13Part1.lean` | 229 | `7583a7135e339f22e461bf0364a2b2861143f8605c1081f2c4a1f6eb507baaad` |
| `lean/PaperIV/Thm13Part2.lean` | 346 | `fcc8fa06bc3a2f883bdc129e76f0f6b9820c2e74ee6ae1a2dfbc7d5e04f353c4` |
| `lean/PaperIV/Thm13Uncond.lean` | 66 | `aa457a1bdef295d7cd68bfbec504f13145f89eb097de31c8f831dbf7ecc4827b` |
| `lean/TensorRanksII/NcrkBlock.lean` | 184 | `87a5b5180816724bcec91a93577bc9a2f32ab340a5f27dc9fa315d9ab7433c47` |
| `lean/TensorRanksII/NcrkDefs.lean` | 173 | `66aaa64770a9b6ec238332aacaf147a738fc2407478df6e17a7e330eea83c427` |
| `lean/TensorRanksII/NcrkG.lean` | 150 | `fe80de33badb5b8aee05637252f5e04c823953c05fd0fd7daea8267a285eae85` |
| `lean/TensorRanksII/NcrkGBound.lean` | 212 | `041679daa5dd6bd5d8269df493b9987b68337414868426b9d506efc2dd8b2694` |
| `lean/TensorRanksII/NcrkPopcount.lean` | 123 | `1efbe8f2cdaf4e0f8e0f1eeb156ae62bac8c87c43eca0d0492a48aa127ee7108` |
| `lean/TensorRanksII/NcrkRank2.lean` | 443 | `2493a99b0f702043d95562022d6650e32ab8e038a38a2bb69542c5e0d1e9eaa2` |
| `lean/TensorRanksII/NcrkRank2Prim.lean` | 442 | `f6a1c6424908b3466f39e5ce274b286192216cd1bb474e301ab8132fc49e5f32` |
| `lean/TensorRanksII/NcrkRank2Struct.lean` | 295 | `da2b795ebe617254a6faf383d38631fa098ae4b21d5958ba527ec14e47e21d0d` |
| `lean/TensorRanksII/NcrkRec.lean` | 196 | `a4f318c249ccbe3dc8c6c35d29ad48431a5e635a2210c7fd00c5aa931198a62f` |
| `lean/TensorRanksII/NcrkTransport.lean` | 201 | `09f9b1e6e2fafd8d28b50f0b77b49bd24c81785c7824f500880b198bc93e0f31` |
| `lean/PaperIVCheck/AxPaperIV.lean` | 224 | `72b2472e020342fd05fc9d5230d8beeaf0b8484c64b907a4e7701a821d8e4efd` |
| `lean/Bridge/Dkss.lean` | 281 | `3782ed5a8f8b88e4b34bf3910a2e3f4a661ebe376ba48479c1197043c6194b0c` |
| `lean/Bridge/Encode.lean` | 254 | `2d41010ead9afe5ff01eb3c61c449e4bc2dcf5f8446e741c4c076bd9a701e8cb` |
| `lean/Bridge/Iface.lean` | 31 | `f7c546c2747b4e76bb64adf2be0ea1baaaf2531bb44eba66e515d83b9e6cd8ec` |
| `lean/Bridge/MZGlue.lean` | 259 | `7f12b20c3c772d49672aef28b37d253addfbe3ba191bb9f5088fa800c34956c0` |
| `lean/Bridge/MZIface.lean` | 46 | `da52a86e6827071dc1df9151f5f1ee1cf04c11cd0508c63a64877d75c8619d69` |
| `lean/Bridge/MZMain.lean` | 17 | `3ae6260e4b3b05deda3c942e9390b15c07b2c235a2944e9abd52e1b92af2265e` |
| `lean/Bridge/MZSDomain.lean` | 18 | `aba292e04c69efcece264c9bbc84d3d425199bae2225034a23a75be0327a7cd9` |
| `lean/Bridge/MZSIface.lean` | 86 | `a27c4fb0e7b76f05a1b538b11bab2ee6ce3d3c996b7e08716db4d3d00d4da144` |
| `lean/Bridge/MZSInit.lean` | 164 | `2331b228e147ec3a7825ecfb4375567a1c0933a7f5058ba9a55a1b65f60d6420` |
| `lean/Bridge/MZSMain.lean` | 44 | `65cc20c2d28b29134b797a0a376d4d98f872441521c1159097f44941d901b849` |
| `lean/Bridge/MZSPr.lean` | 50 | `967d4ee94932dd47b4505f0ce482f6539e00bd63d9e8e18ab1900a087e090987` |
| `lean/Bridge/MZSPrAux.lean` | 379 | `5ffa594e62ec2134db3c46fdf12d72504118968f9af192607d2e0c1ebf862007` |
| `lean/Bridge/MZSRank.lean` | 310 | `e2dd3ed7150062b0e7bc75729c9cb16545148394778852003ebe716131ee1956` |
| `lean/Bridge/Main.lean` | 64 | `94b80f20bd18a18a694d4248e447e50938e591074dd234b0e03abd3566c487fd` |
| `lean/Bridge/Mmax.lean` | 158 | `1b35e006537a56d8fd43a03db0aa63e9c05a03d78d4e5cad4b5e02bc3563aa9d` |
| `lean/Bridge/Order.lean` | 225 | `faacab83799b45f77a4e8610194cb15871ab410e038a8545e524957231567498` |
| `lean/MLNC/Alt3Syz.lean` | 153 | `7916940ab6a78dea43d7bdde5894d28fe07d044c4a39516f607cfc0a4b567b69` |
| `lean/MLNC/Blowup.lean` | 175 | `5fc30bc7e5efb583776075d7cb9414ce7e2cd849ced15a91ce30cdd16bd16016` |
| `lean/MLNC/CrOne.lean` | 196 | `df868c0f7c3317291f061e137880bc381c528a3bb35ab958e362d940f2d9db4c` |
| `lean/MLNC/CrOneAux.lean` | 312 | `77506545c60e05301a82d692db4d2ffd047db54403720b4bfc9c55261b51e461` |
| `lean/MLNC/Dim3Exact.lean` | 340 | `a4fba6f6efee234caebbedd1284144772faad91f6eda4ea2e11528d23f340fb0` |
| `lean/MLNC/FieldInv.lean` | 139 | `d36787b1bfb4b1298ffbf69f526f74c15b050ccf72d854aff04ed9eeda6596b1` |
| `lean/MLNC/FieldInvA.lean` | 241 | `43bf60370adfff82f5014dd8448af234d909b93602d385642bb43f47754b5790` |
| `lean/MLNC/FieldInvB.lean` | 134 | `c7b98c8d982eba39de5791717936db60eee413fc21ab6718e00e97428e223a91` |
| `lean/MLNC/HigherId.lean` | 210 | `e56c0795d4d5ff9bb4c2083f02f16975a08f431c2416c470e29aed2b449a87dd` |
| `lean/MLNC/HigherId2.lean` | 262 | `260696efa0fceb7631052a2f15bc0555fb9022c81b941c7c57e40e393fb42563` |
| `lean/MLNC/Kron.lean` | 112 | `fb6ea32014ca175a93e69c6ba7d915465f8de05378fd999175e9c5c58be6c433` |
| `lean/MLNC/Main.lean` | 54 | `17d2a01fdf987e6e942d65b4e5444d3c8f3390a990cca1c6a86f1ce1ad9b1b85` |
| `lean/MLNC/Popcount.lean` | 278 | `5957a06cedea1c56fe113e8b65495b5d254856121ae969487d65217046525ff2` |
| `lean/MLNC/PopcountF.lean` | 100 | `cf81994640d750b818f4377c3e1b7cf28bc975035482154384d9b6ec21e31241` |
| `lean/MLNC/PrAccount.lean` | 624 | `79970bef20ae6dc5444e9fcd14ef0a1e916464bd1159e46e35f64c0531bc4239` |
| `lean/MLNC/PrCons.lean` | 359 | `89b4ca97c00f23bb1d4d6cb212fccd41ec4a4a24b211da05b05ca3e5d71b4030` |
| `lean/MLNC/PrConv.lean` | 198 | `9b8e41b6cbebb97697ec9f8b0218cbdcdf048bcb71056969ea3c475dc3d19835` |
| `lean/MLNC/PrConvAux.lean` | 184 | `271100a71fefcd6dd793827c9287540162c2141d1e14e5ce5a96cdcd4e63244e` |
| `lean/MLNC/PrIface.lean` | 154 | `905cae370c614ae873e32b7c8493660308ca57ebaa301eee5b32ebcfd2f6060c` |
| `lean/MLNC/PrPoly.lean` | 286 | `2042fd9168588b2c747cfe960e3c6628c0710ae3bf5a5b2db8d83dc567c875ea` |
| `lean/MLNC/PrPolyAux.lean` | 165 | `16bda09b135c98c3582b971f353e62536ccb12ff9737285ce672842eb5a636d5` |
| `lean/MLNC/PrReduce.lean` | 354 | `8f4d4e1af74a556c12e4b25de79e07f9d099360e6eebf860ad3431213ed7e542` |
| `lean/MLNC/PrShift.lean` | 191 | `ea7e9eef2934024694509f7d9cd67740617f948fe17218afecbe418daa6a2871` |
| `lean/MLNC/PrUbMain.lean` | 26 | `98104c6bcb5cc3b0af3f16b347a2e75029d949324e713350bf1c781a53f7bd10` |
| `lean/MLNC/Spec.lean` | 111 | `37b299501ba14f5a4815fb99d649da52924980c046be2b576d01957f1d4ce2fe` |
| `lean/MLNC/Spec2.lean` | 29 | `7551a58b38f00f071a4f93566c30e6491c0f8af2ef14000e9986b3931c445d99` |
| `lean/MLNC/Spec3.lean` | 30 | `fd37750760385939fa84aace84e906190f04d8c729221ce97b6159f0e75c9738` |
| `lean/MLNC/Spec4.lean` | 26 | `9aada61a17609777df4b67f04cba9a2207bfdadd58579a44244b89c7960785bf` |
| `lean/MLNC/Spec5.lean` | 21 | `60d7bad822513aba42df1873b51c2d235533a64b0a0810ac4334e45e6d0354ed` |
| `lean/MLNC/Spec6.lean` | 29 | `6ec2bf835093b17dc0e510faf52e43b80fa9be3deacea340007d36a721ad2659` |
| `lean/MLNC/Spec7.lean` | 33 | `c63df07058b292ed1e46bf2b95edbd273a7ab58157aa705288f21b4f48fffbd6` |
| `lean/MLNC/Spec8.lean` | 25 | `2f1f47922eea7f151c28596db80b3211f3ffae26d148f056a2bb9824989f0bd3` |
| `lean/MLNC/Spec9.lean` | 48 | `177dcc213f996ded4815d749222d8b13f23bdce30d1bdbdb6a350cefc0230895` |
| `lean/MLNC/TightRanks.lean` | 147 | `926613f2807b2a46acae9b3e04351ea0ef8f1912eeda542a8d186191c4de5d14` |
| `lean/MLNC/TightSup.lean` | 172 | `9da3928a4480ec4d677e3797d579f79e65cdf1453a8afcbad271758caaff7aac` |
| `lean/MLNC/Toeplitz.lean` | 479 | `16be30d4b1783367f913d0bbf5a72987b6a2c0a8e11dc2e91d8cd83e577cc919` |
| `lean/MLNC/Wedge.lean` | 237 | `a7b7b9c2b887953b2da66f4628c1bffbcf585b0ab4fe5b832eeaa0d6810bbbf7` |

## Build procedure

Each file was compiled, in the order of `lean/BUILD_ORDER.txt`, with
`lean -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false --threads=1 -o <olean> -i <ilean> <file>`
(Lean `v4.35.0`), with `LEAN_PATH` = a new, initially empty olean directory followed by a prebuilt Mathlib at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependency packages. `build_final/RESULTS.txt` records, per module, the exit code and the
SHA-256 of the compiled source; `build_final/<module>.out` is the compiler output (empty when there were no messages).

`audits/*.md` and `build_final/` are redacted copies (absolute paths made package-relative, build host
and internal build identifiers removed). The Lean sources are byte-identical to the sources whose hashes the build
recorded (table above). `LICENSE` is the Apache-2.0 text.
