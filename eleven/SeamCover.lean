module
public import SeamPlan
public import SeamData
@[expose] public section

/-! Integer proposals for a cover.  All bounds are proved using proofs
reduced by the kernel, including the height and angular tests. -/
namespace ElevenPilot.Pressure.Seam
open StarterPanel
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000000
set_option Elab.async false
def rowPage (i : ℕ) : ℕ :=
  (if i < 3 then
  (if i < 1 then
  0x8146518146528246d480ca3a82359280b601814fb9814fba82505080b60182359280a1c881465c81465d82359280ca3a821ad580a1c8812fd9812fda821ad580f2ac81e55a80ca3a81435c81435d821ad580ca3a81e55a80a1c881591981591a82592c80a1c8824bd5808d8f81625c81625d82616d808d8f824bd5807956815b4c815b4d824bd580a1c882363e807956816b9e816b9f82691780795682533780651d8174b78174b882703080651d8253378050e4816e6d816e6e82533780795682363e8050e4817daa817dab8276ba8050e4825eb0803cab818672818673827cba803cab825eb0802872818f15818f168282318028728272e98014398197868197878287238014398272e980000081939a81939b8272e9802872825eb0800000818166818167825eb08050e482363e8028728193fc8193fd825eb080287282363e80000081614c81614d82363e80a1c881e55a8050e4818a5c818a5d82363e8050e481e55a800000810abe80f92a81e55a81439181db3d81397481087781087881db3d81439181d120813974810ced810cee81e55a81397481d120812f578106b78106b881d12081439181bce7812f5781101381101481e55a812f5781bce7811b1e8102e38102e481bce7814391819475811b1e81168281168381e55a811b1e81947580f2ac80fd6980fd6a81947581439181439180f2ac812cdc812cdd81e55a80f2ac81439180a1c8816ebc816ebd81e55a80a1c881439180000080dc4c80dc4d81439181439180000080a1c8816eec816eed81439180a1c8800000800000
  else (if i < 2 then
  0x80a90c80a90d80f84281e55a80ba318194758091bc8091bd80ba3181e55a807c2181947580b51e80b51f80f842819475807c218143918061dc8061dd807c2181e55a80000081439181140e81027a81f8da81413181f24b8138448117588105c481ff3d81384481f24b812f5781109280fefe81f24b81439181e55a8139748110be80ff2a81f24b81397481e55a812f57811b2081098c820645812f5781f93881253a811ed7810d43820d1681253a820327811b1e81199e81080a82032781253a81f938811b1e81147e8102ea81f938812f5781ef4981253a8111c48111c581ef49812f5781e55a81253a81166b81166c81f93881253a81e55a811b1e81269481150082151c8116b9820ffc810ecf812bf4811a60821a1d810ecf820ffc8106e5812174810fe0820ffc811b1e8205dc811101812174810fe0820ffc8111018205dc8106e58132b48121208220568106e582161d80fcc88139b481282082265e80fcc8821e3d80f2ac8129f18129f2821e3d80fcc882161d80f2ac8124f68124f782161d8106e58205dc80fcc881285181285282161d80fcc88205dc80f2ac811bbe810a2a8205dc811b1e81fdbb811101811a0a811a0b81fdbb811b1e81f59b811101811e92811e938205dc81110181f59b8106e58118da8118db81f59b811b1e81e55a8106e58122268122278205dc8106e581e55a80f2ac8140d4812f40822c3780f2ac82265b80e88f8135d18135d28231e280e88f82265b80de7381305981305a82265b80f2ac821ad580de73813ca1813ca2823cb180de73821ad580ca3a
  else 0x80914f80915080d147823cf680c9b58234f180949680949780d9398234f180c9b5822cec808e2a808e2b80c9b58240ec80c1f38238da808ac8808ac980c1f38244c880ba318238da808eba808ebb80c9b58238da80ba31822cec80961680961780d939822cec80c9b58215118090e88090e980c9b5822cec80ba3182151180a30980a30a80f84282151180d93981e55a8098b98098ba80d93982151180ba3181e55a8086e88086e980ba3182488c80b26f8243a380831880831980b26f824c3880aaad8243a38086cc8086cd80ba318243a380aaad823b0f807db0807db180aaad825348809b29823b0f80862680862780ba31823b0f809b298222d6807620807621809b298259fa808ba5824194806eb6806eb7808ba5826052807c21824194807742807743809b29824194807c218222d68085d18085d280ba318222d6807c2181e55a806767806768807c21826651806c9c825644806030806031806c9c826bf9805d188256448055f78055f8805d1882764b803e108256448066b28066b3807c21825644805d1882363e8058d58058d6805d18825644803e1082363e804b3d804b3e803e10827af9802e8c826f0380446d80446e802e8c827f56801f08826f03804925804926803e10826f03801f08825eb0803daa803dab801f08828363800f848272e9803702803703800f848287238000008272e9803b5a803b5b801f088272e9800000825eb08043d68043d7803e10825eb080000082363e8064e18064e2807c2182363e803e1081e55a80464980464a803e1082363e80000081e55a))
  else (if i < 5 then
  (if i < 4 then
  0x80bd7380bd7481365281f44a8126ce81eb2f80b74280b7438126ce81fd6681174a81eb2f80af03809d6f81162e8212af81129482105780ad7c80ad7d811294821501810efa82105780ac0680ac07810efa82174c810b608214f380aa8b80aa8c810b608219908107c68214f380ac3e80ac3f810efa8214f38107c682105780af84809df081174a8210578107c682071f80a8d880a8d9810783821c108103c38219ba80a76c80a76d8103c3821e5e8100048219ba80a91b80a91c8107c68219ba81000482151780a5c580a5c68100048220ba80fc23821c1380a42980a42a80fc2382230f80f842821c1380a64e80a64f810004821c1380f84282151780a94b80a94c8107c682151780f84282071f80b0d080b0d181174a82071f8107c681eb2f80abfb80abfc8107c682071f80f84281eb2f80be5780be5881365281eb2f81174a81b35080b52080b52181174a81eb2f80f84281b35080da7080da7181746381b35081555a817b7080d25980d25a81555a81b350813652817b7080e54b80e54c817463817b7081365281439180c7ab80c7ac81365281b35080f84281439180a09a80a09b80f5278228fe80ee2b8224e7809db0809db180ee2b822cff80e7308224e7809ab7809ab880e7308230e980e034822cd28097bd8097be80e0348234be80d939822cd2809ac7809ac880e730822cd280d9398224e780a1c180902d80f8428224e780e8bd821cfc80a2ff80a30080f842821cfc80e8bd821511809c97809c9880e8bd8224e780d93982151180948680948780d8da82390080d1478234f1
  else 0x80eab880eab981936b81864f8174638164f080f88780f88881b2748164f081746381439180d21f80c08b81643781db7f815e7a81d6c980cf7980bde5815e7a81e01f8158bd81d6c980cce780bb538158bd81e4ac81530081dff680ca3080b89c81530081e923814d4481dff680cce780bb538158bd81dff6814d4481d6c980c7b180b61d814d4481ed8881478781e88580c50a80b37681478781f1d98141cb81e88580c28180b0ed8141cb81f617813c0e81f16380c00e80ae7a813c0e81fa4281365281f16380c28180b0ed8141cb81f16381365281e88580c7b180b61d814d4481e8858141cb81dfa780c7ee80c7ef814d4481dfa78141cb81d6c980c32080c3218141cb81e88581365281d6c980d71880c584816f1281d1fa8169f881cda580d4b180c31d8169f881d63e8164de81cda580d98580c7f181746381cda58164de81c50c80d28780c0f38164de81d6c981555a81cdea80d28780c0f38164de81cdea81555a81c50c80d98580c7f181746381c50c8164de81bc2e80d98580c7f181746381bc2e8164de81b35080d34680d3478164de81c50c81555a81b35080cba080cba181555a81d6c98145d681c50c80c7b180c7b28145d681d6c981365281c50c80cec280cec381555a81c50c81365281b35080bb5680a9c28131ef820218812b4581fd6680b85680a6c2812b458206b181249c81fd6680b56a80a3d681249c820b32811df382068180b26d80a0d9811df3820f9d81174a82068180b56a80a3d681249c82068181174a81fd6680bd6280abce81365281fd668126ce81f44a)
  else (if i < 6 then
  0x80e81680d6828196b38196fe818e1f818ea680e97d80e97e8196b3818ea6818e1f81864f80e60f80e610818e1f8196fe81858b81864f80e15e80cfca81858b81a7ae817cf7819f5680e2a780e2a881858b819f56817cf78196fe80def680def7817cf781a7ae8174638196fe80e45c80e45d81858b8196fe81746381864f80fede80ed4a81cd658179ca81c451816f5d8102dc80f14881d62f816f5d81cd408164f080febe80ed2a81cd40816f5d81c4518164f080fad480e94081c4518183ba81bb6281759f80f70680e57281bb6281864f81b274817df780f70680e57281bb62817df781b27481759f80fad480e94081c45181759f81bb62816d4780fade80e94a81c451816d4781bb628164f080f70680e57281bb6281759f81b274816d4780f80e80f80f81bb62816d4781b2748164f081099280f7fe81e3b0815f9781da9681544081054b80f3b781da968164f081d17c815c9881054b80f3b781da96815c9881d17c815440810cb980fb2581ea3081544081e100814be8810fb380fe1f81f085814be881e10081439181084680f6b281e10081544081d17c814be881084680f6b281e100814be881d17c8143918100ba80ef2681d17c8164f081c1f8815c988100fe80ef6a81d17c815c9881c1f881544080fb6880fb6981c1f88164f081b2748154408102a48102a581d17c81544081b27481439180f33a80e1a681b27481864f81a2ef817df780f33e80e1aa81b274817df781a2ef81759f80edbb80edbc81a2ef81864f81936b81759f80f48380f48481b27481759f81936b8164f0
  else 0x80ef1980dd8581a85981a0da819f868197eb80eb8c80d9f8819f8681a9888196b381a0b980eb8c80d9f8819f8681a0b98196b38197eb80f29880e10481b0cd8197eb81a7db818f1d80f5ec80e45881b904818f1d81b06f81864f80f26380e0cf81b06f818f1d81a7db81864f80eee280dd4e81a7db8197eb819f47818f1d80eb7280d9de819f478197eb8196b3818f1d80eee780dd5381a7db818f1d819f4781864f80eb7980d9e5819f47818f1d8196b381864f80e52180d38d818f3881b53f818a6181b0b380e32a80d196818a6181b9b981858b81b0b380e80f80d67b8196b381b0b3818e1f81a7ae80e4b480d320818e1f81b0b381858b81a7ae80dfe680ce5281820781c17e817cf781bcee80e15e80cfca81858b81bcee817cf781b85e80dd7580cbe1817cf781c54d8178ad81c0b680db8d80c9f98178ad81c90e81746381c0b680dd7580cbe1817cf781c0b681746381b85e80e15e80cfca81858b81b85e817cf781b00680e15e80cfca81858b81b006817cf781a7ae80dd7580cbe1817cf781b85e81746381b00680dd7580cbe1817cf781b00681746381a7ae80e80f80d67b8196b381a7ae818e1f819f5680e80f80d67b8196b3819f56818e1f8196fe80e4b480d320818e1f81a7ae81858b819f5680e4c180d32d818e1f819f5681858b8196fe)))

def rowRaw (i : ℕ) : ℕ :=
  rowPage (i/32) >>> (144*(i%32))

def rowLane (n k : ℕ) : ℤ :=
  Int.ofNat ((n >>> (24*k)) &&& 16777215) - 8388608

def frame : Chart where
  count := 219
  item i :=
    let r := rowRaw i
    ⟨⟨rowLane r 0,rowLane r 1,rowLane r 2,rowLane r 3⟩,rowLane r 4,rowLane r 5⟩
  plan := (.splitX 82833
  (.splitY 82833
  (.splitX 41416
  (.atBox 0)
  (.atBox 1))
  (.splitY 124250
  (.splitX 41416
  (.atBox 2)
  (.splitX 62124
  (.atBox 3)
  (.splitY 103541
  (.atBox 4)
  (.splitX 72478
  (.atBox 5)
  (.splitY 113895
  (.atBox 6)
  (.splitX 77655
  (.atBox 7)
  (.splitY 119072
  (.atBox 8)
  (.splitX 80244
  (.atBox 9)
  (.splitY 121661
  (.atBox 10)
  (.atBox 11))))))))))
  (.splitX 41416
  (.splitY 144958
  (.splitX 20708
  (.atBox 12)
  (.atBox 13))
  (.splitX 20708
  (.splitY 155312
  (.splitX 10354
  (.atBox 14)
  (.atBox 15))
  (.splitX 10354
  (.splitY 160489
  (.atBox 16)
  (.splitX 5177
  (.atBox 17)
  (.atBox 18)))
  (.splitX 15531
  (.atBox 19)
  (.atBox 20))))
  (.splitX 31062
  (.splitY 152375
  (.atBox 21)
  (.splitX 25885
  (.atBox 22)
  (.atBox 23)))
  (.splitY 150485
  (.atBox 24)
  (.splitX 36239
  (.atBox 25)
  (.atBox 26))))))
  (.splitX 62124
  (.splitY 137941
  (.splitX 51770
  (.atBox 27)
  (.atBox 28))
  (.splitX 51770
  (.splitY 144786
  (.atBox 29)
  (.splitX 46593
  (.atBox 30)
  (.atBox 31)))
  (.splitX 56947
  (.atBox 32)
  (.splitY 140891
  (.atBox 33)
  (.splitX 59535
  (.atBox 34)
  (.atBox 35))))))
  (.splitX 72478
  (.splitY 132572
  (.splitX 67301
  (.atBox 36)
  (.splitY 128411
  (.atBox 37)
  (.splitX 69889
  (.atBox 38)
  (.splitY 130491
  (.atBox 39)
  (.atBox 40)))))
  (.splitX 67301
  (.splitY 136733
  (.splitX 64712
  (.atBox 41)
  (.atBox 42))
  (.splitX 64712
  (.splitY 138813
  (.atBox 43)
  (.atBox 44))
  (.atBox 45)))
  (.splitY 135164
  (.splitX 69889
  (.atBox 46)
  (.atBox 47))
  (.splitX 69327
  (.atBox 48)
  (.atBox 49)))))
  (.splitX 77655
  (.splitY 129336
  (.splitX 75066
  (.atBox 50)
  (.splitY 126793
  (.atBox 51)
  (.atBox 52)))
  (.splitX 75066
  (.splitY 131879
  (.atBox 53)
  (.atBox 54))
  (.atBox 55)))
  (.splitY 127563
  (.splitX 80244
  (.atBox 56)
  (.atBox 57))
  (.splitX 79940
  (.atBox 58)
  (.atBox 59)))))))))
  (.splitY 63554
  (.splitX 124250
  (.splitY 31777
  (.atBox 60)
  (.splitX 103541
  (.atBox 61)
  (.splitY 47665
  (.atBox 62)
  (.atBox 63))))
  (.splitY 31777
  (.splitX 144958
  (.splitY 15888
  (.atBox 64)
  (.atBox 65))
  (.splitY 15888
  (.splitX 155312
  (.atBox 66)
  (.splitY 7944
  (.splitX 160489
  (.atBox 67)
  (.splitY 3972
  (.atBox 68)
  (.atBox 69)))
  (.splitX 159491
  (.atBox 70)
  (.splitY 11916
  (.atBox 71)
  (.atBox 72)))))
  (.splitX 153156
  (.splitY 23832
  (.atBox 73)
  (.atBox 74))
  (.splitY 23832
  (.atBox 75)
  (.splitY 27804
  (.atBox 76)
  (.atBox 77))))))
  (.splitY 47665
  (.splitX 139990
  (.atBox 78)
  (.splitY 39721
  (.splitX 147860
  (.atBox 79)
  (.splitY 35749
  (.atBox 80)
  (.atBox 81)))
  (.splitX 146191
  (.atBox 82)
  (.splitY 43693
  (.atBox 83)
  (.splitX 148387
  (.atBox 84)
  (.splitY 45679
  (.atBox 85)
  (.atBox 86)))))))
  (.splitX 136465
  (.splitY 55609
  (.atBox 87)
  (.atBox 88))
  (.splitY 55609
  (.splitX 142572
  (.splitY 51637
  (.atBox 89)
  (.atBox 90))
  (.splitY 51637
  (.splitX 145626
  (.atBox 91)
  (.splitY 49651
  (.atBox 92)
  (.atBox 93)))
  (.splitX 144625
  (.atBox 94)
  (.splitY 53575
  (.atBox 95)
  (.atBox 96)))))
  (.splitX 140519
  (.splitY 59581
  (.atBox 97)
  (.splitX 138492
  (.atBox 98)
  (.atBox 99)))
  (.splitY 59184
  (.splitX 142546
  (.atBox 100)
  (.splitY 57396
  (.atBox 101)
  (.atBox 102)))
  (.splitY 60971
  (.atBox 103)
  (.atBox 104)))))))))
  (.splitY 95331
  (.splitX 111440
  (.splitY 79442
  (.atBox 105)
  (.splitX 97136
  (.atBox 106)
  (.splitY 87386
  (.atBox 107)
  (.atBox 108))))
  (.splitY 79442
  (.splitX 125743
  (.splitY 71498
  (.atBox 109)
  (.atBox 110))
  (.splitY 71498
  (.splitX 132895
  (.splitY 67526
  (.atBox 111)
  (.atBox 112))
  (.splitY 67526
  (.splitX 136471
  (.atBox 113)
  (.splitY 65540
  (.splitX 138259
  (.atBox 114)
  (.splitY 64547
  (.atBox 115)
  (.atBox 116)))
  (.splitX 137658
  (.atBox 117)
  (.splitY 66499
  (.atBox 118)
  (.atBox 119)))))
  (.splitX 135255
  (.atBox 120)
  (.splitY 69370
  (.splitX 136435
  (.atBox 121)
  (.splitY 68448
  (.atBox 122)
  (.atBox 123)))
  (.splitY 70292
  (.atBox 124)
  (.atBox 125))))))
  (.splitX 130406
  (.splitY 75470
  (.atBox 126)
  (.splitX 128074
  (.atBox 127)
  (.atBox 128)))
  (.splitY 74908
  (.splitX 132737
  (.atBox 129)
  (.splitY 73203
  (.atBox 130)
  (.atBox 131)))
  (.splitY 76613
  (.atBox 132)
  (.atBox 133))))))
  (.splitX 120521
  (.splitY 87386
  (.splitX 115980
  (.atBox 134)
  (.splitY 83414
  (.atBox 135)
  (.atBox 136)))
  (.splitX 115980
  (.splitY 91358
  (.atBox 137)
  (.splitX 113710
  (.atBox 138)
  (.atBox 139)))
  (.splitY 91358
  (.splitX 118250
  (.atBox 140)
  (.atBox 141))
  (.splitX 118181
  (.atBox 142)
  (.splitY 92664
  (.atBox 143)
  (.atBox 144))))))
  (.splitY 85316
  (.splitX 125061
  (.splitY 82379
  (.atBox 145)
  (.splitX 122791
  (.atBox 146)
  (.atBox 147)))
  (.splitY 82379
  (.splitX 127331
  (.atBox 148)
  (.splitY 80910
  (.atBox 149)
  (.atBox 150)))
  (.splitY 83847
  (.atBox 151)
  (.atBox 152))))
  (.splitY 88253
  (.splitX 122870
  (.atBox 153)
  (.splitY 86784
  (.atBox 154)
  (.atBox 155)))
  (.splitY 89722
  (.atBox 156)
  (.atBox 157)))))))
  (.splitX 99919
  (.splitY 111220
  (.splitX 91376
  (.atBox 158)
  (.splitY 103275
  (.atBox 159)
  (.splitX 95647
  (.atBox 160)
  (.splitY 107247
  (.atBox 161)
  (.splitX 97783
  (.atBox 162)
  (.atBox 163))))))
  (.splitX 91376
  (.splitY 119164
  (.splitX 87104
  (.atBox 164)
  (.splitY 115192
  (.atBox 165)
  (.splitX 89240
  (.atBox 166)
  (.atBox 167))))
  (.splitX 87104
  (.splitY 123136
  (.splitX 84968
  (.atBox 168)
  (.atBox 169))
  (.splitX 84968
  (.atBox 170)
  (.atBox 171)))
  (.splitY 121494
  (.splitX 89240
  (.atBox 172)
  (.atBox 173))
  (.atBox 174))))
  (.splitY 115793
  (.splitX 95647
  (.splitY 113506
  (.splitX 93511
  (.atBox 175)
  (.atBox 176))
  (.splitX 93511
  (.atBox 177)
  (.atBox 178)))
  (.splitY 113506
  (.splitX 97783
  (.atBox 179)
  (.atBox 180))
  (.atBox 181)))
  (.splitX 94045
  (.splitY 118080
  (.atBox 182)
  (.atBox 183))
  (.atBox 184)))))
  (.splitY 104115
  (.splitX 108462
  (.splitY 99723
  (.splitX 104190
  (.atBox 185)
  (.splitY 97527
  (.atBox 186)
  (.splitX 106326
  (.atBox 187)
  (.atBox 188))))
  (.splitX 104190
  (.splitY 101919
  (.atBox 189)
  (.splitX 102054
  (.atBox 190)
  (.atBox 191)))
  (.splitY 101919
  (.splitX 106326
  (.atBox 192)
  (.atBox 193))
  (.splitX 106326
  (.atBox 194)
  (.atBox 195)))))
  (.splitY 99723
  (.splitX 112734
  (.splitY 97527
  (.splitX 110598
  (.atBox 196)
  (.atBox 197))
  (.splitX 110598
  (.atBox 198)
  (.atBox 199)))
  (.splitY 97527
  (.splitX 114870
  (.atBox 200)
  (.splitY 96429
  (.atBox 201)
  (.atBox 202)))
  (.splitX 113902
  (.atBox 203)
  (.atBox 204))))
  (.splitX 110771
  (.splitY 101919
  (.atBox 205)
  (.atBox 206))
  (.splitY 100961
  (.atBox 207)
  (.atBox 208)))))
  (.splitX 104427
  (.splitY 108507
  (.splitX 102173
  (.splitY 106311
  (.atBox 209)
  (.atBox 210))
  (.splitY 106311
  (.atBox 211)
  (.atBox 212)))
  (.splitX 102173
  (.splitY 110703
  (.atBox 213)
  (.atBox 214))
  (.atBox 215)))
  (.splitY 106374
  (.splitX 106681
  (.atBox 216)
  (.atBox 217))
  (.atBox 218))))))))

theorem enclosure : follows frame frame.plan start = true := by decide +kernel

/- Recompute only a few angular tests in each kernel reduction.
   The merge rule reconstructs exactly the original binary interval. -/
private def ArcRun (k i : ℕ) : Prop :=
  testRange (fun j => decide (frame.count ≤ j) || (frame.item j).check chart 10) k i = true

private theorem chunkJoin {k i : ℕ} (a : ArcRun k i) (b : ArcRun k (i + 2 ^ k)) :
    ArcRun (k + 1) i := by
  rw [ArcRun, testRange, Bool.and_eq_true]
  exact ⟨a, b⟩

private theorem chunkTail {k i : ℕ} (h : frame.count ≤ i) : ArcRun k i := by
  rw [ArcRun]
  induction k generalizing i with
  | zero =>
    rw [testRange, Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl h
  | succ k ih =>
    rw [testRange, Bool.and_eq_true]
    exact ⟨ih h, ih (Nat.le_trans h (Nat.le_add_right i (2 ^ k)))⟩

private theorem a0 : ArcRun 2 0 := by unfold ArcRun; decide +kernel
private theorem a4 : ArcRun 2 4 := by unfold ArcRun; decide +kernel
private theorem a8 : ArcRun 2 8 := by unfold ArcRun; decide +kernel
private theorem a12 : ArcRun 2 12 := by unfold ArcRun; decide +kernel
private theorem a16 : ArcRun 2 16 := by unfold ArcRun; decide +kernel
private theorem a20 : ArcRun 2 20 := by unfold ArcRun; decide +kernel
private theorem a24 : ArcRun 2 24 := by unfold ArcRun; decide +kernel
private theorem a28 : ArcRun 2 28 := by unfold ArcRun; decide +kernel
private theorem a32 : ArcRun 2 32 := by unfold ArcRun; decide +kernel
private theorem a36 : ArcRun 2 36 := by unfold ArcRun; decide +kernel
private theorem a40 : ArcRun 2 40 := by unfold ArcRun; decide +kernel
private theorem a44 : ArcRun 2 44 := by unfold ArcRun; decide +kernel
private theorem a48 : ArcRun 2 48 := by unfold ArcRun; decide +kernel
private theorem a52 : ArcRun 2 52 := by unfold ArcRun; decide +kernel
private theorem a56 : ArcRun 2 56 := by unfold ArcRun; decide +kernel
private theorem a60 : ArcRun 2 60 := by unfold ArcRun; decide +kernel
private theorem a64 : ArcRun 2 64 := by unfold ArcRun; decide +kernel
private theorem a68 : ArcRun 2 68 := by unfold ArcRun; decide +kernel
private theorem a72 : ArcRun 2 72 := by unfold ArcRun; decide +kernel
private theorem a76 : ArcRun 2 76 := by unfold ArcRun; decide +kernel
private theorem a80 : ArcRun 2 80 := by unfold ArcRun; decide +kernel
private theorem a84 : ArcRun 2 84 := by unfold ArcRun; decide +kernel
private theorem a88 : ArcRun 2 88 := by unfold ArcRun; decide +kernel
private theorem a92 : ArcRun 2 92 := by unfold ArcRun; decide +kernel
private theorem a96 : ArcRun 2 96 := by unfold ArcRun; decide +kernel
private theorem a100 : ArcRun 2 100 := by unfold ArcRun; decide +kernel
private theorem a104 : ArcRun 2 104 := by unfold ArcRun; decide +kernel
private theorem a108 : ArcRun 2 108 := by unfold ArcRun; decide +kernel
private theorem a112 : ArcRun 2 112 := by unfold ArcRun; decide +kernel
private theorem a116 : ArcRun 2 116 := by unfold ArcRun; decide +kernel
private theorem a120 : ArcRun 2 120 := by unfold ArcRun; decide +kernel
private theorem a124 : ArcRun 2 124 := by unfold ArcRun; decide +kernel
private theorem a128 : ArcRun 2 128 := by unfold ArcRun; decide +kernel
private theorem a132 : ArcRun 2 132 := by unfold ArcRun; decide +kernel
private theorem a136 : ArcRun 2 136 := by unfold ArcRun; decide +kernel
private theorem a140 : ArcRun 2 140 := by unfold ArcRun; decide +kernel
private theorem a144 : ArcRun 2 144 := by unfold ArcRun; decide +kernel
private theorem a148 : ArcRun 2 148 := by unfold ArcRun; decide +kernel
private theorem a152 : ArcRun 2 152 := by unfold ArcRun; decide +kernel
private theorem a156 : ArcRun 2 156 := by unfold ArcRun; decide +kernel
private theorem a160 : ArcRun 2 160 := by unfold ArcRun; decide +kernel
private theorem a164 : ArcRun 2 164 := by unfold ArcRun; decide +kernel
private theorem a168 : ArcRun 2 168 := by unfold ArcRun; decide +kernel
private theorem a172 : ArcRun 2 172 := by unfold ArcRun; decide +kernel
private theorem a176 : ArcRun 2 176 := by unfold ArcRun; decide +kernel
private theorem a180 : ArcRun 2 180 := by unfold ArcRun; decide +kernel
private theorem a184 : ArcRun 2 184 := by unfold ArcRun; decide +kernel
private theorem a188 : ArcRun 2 188 := by unfold ArcRun; decide +kernel
private theorem a192 : ArcRun 2 192 := by unfold ArcRun; decide +kernel
private theorem a196 : ArcRun 2 196 := by unfold ArcRun; decide +kernel
private theorem a200 : ArcRun 2 200 := by unfold ArcRun; decide +kernel
private theorem a204 : ArcRun 2 204 := by unfold ArcRun; decide +kernel
private theorem a208 : ArcRun 2 208 := by unfold ArcRun; decide +kernel
private theorem a212 : ArcRun 2 212 := by unfold ArcRun; decide +kernel
private theorem a216 : ArcRun 2 216 := by unfold ArcRun; decide +kernel

theorem angles : each frame.count (fun i => (frame.item i).check chart 10) = true := by
  change ArcRun 8 0
  exact (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin a0 a4) (chunkJoin a8 a12)) (chunkJoin (chunkJoin a16 a20) (chunkJoin a24 a28))) (chunkJoin (chunkJoin (chunkJoin a32 a36) (chunkJoin a40 a44)) (chunkJoin (chunkJoin a48 a52) (chunkJoin a56 a60)))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin a64 a68) (chunkJoin a72 a76)) (chunkJoin (chunkJoin a80 a84) (chunkJoin a88 a92))) (chunkJoin (chunkJoin (chunkJoin a96 a100) (chunkJoin a104 a108)) (chunkJoin (chunkJoin a112 a116) (chunkJoin a120 a124))))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin (chunkJoin a128 a132) (chunkJoin a136 a140)) (chunkJoin (chunkJoin a144 a148) (chunkJoin a152 a156))) (chunkJoin (chunkJoin (chunkJoin a160 a164) (chunkJoin a168 a172)) (chunkJoin (chunkJoin a176 a180) (chunkJoin a184 a188)))) (chunkJoin (chunkJoin (chunkJoin (chunkJoin a192 a196) (chunkJoin a200 a204)) (chunkJoin (chunkJoin a208 a212) (chunkJoin a216 (chunkTail (by decide : frame.count ≤ 220))))) (chunkTail (by decide : frame.count ≤ 224)))))

theorem checked : Valid frame chart Soft233.table.depth :=
  ⟨enclosure,fun i hi => each_sound angles i hi⟩

end ElevenPilot.Pressure.Seam
