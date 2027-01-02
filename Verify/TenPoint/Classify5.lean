import Verify.TenPoint.Bridge

namespace TenVC

def ends5 : List ℕ := [0xac20fee8, 0xfbd8d840, 0xd840fee8, 0xfbd0b888, 0xfee8e088, 0xfbd8e088, 0xbb88f1d0, 0xfec8e0a8, 0xfdc8e0a8, 0xfde8c0a8, 0xfde8a0c8, 0xfbd8a0c8, 0xfbd880d8, 0xfbd840d8, 0xfea8c0e8, 0xfee880e8, 0xfde820e8, 0xfbd81350, 0xe2c0fea8, 0x3a08fbd8, 0xfbd8e240, 0x2e20fee8, 0xfec8a2e0, 0xfe88e2e0, 0xddc0f8a8, 0xe840fde8, 0x7110fbd8, 0x7210fbd8, 0x1b10fbd8, 0xd810fbd8, 0x5310fbd8, 0xfde8e440, 0xfde8c580, 0x3a10fbd8, 0xfee8e880, 0xfbd0a8c8, 0xfbd808d8, 0xfdc0a8e8, 0xfde84d08, 0xcac8fb50, 0xfbd08ac8, 0xfbc8a098, 0xfbd82098, 0xfaa80ce8, 0x1d087f68, 0x71207f68, 0xe48fea8, 0x74107778, 0x77782270, 0xfde04548, 0xfce8a980, 0x77782038, 0x3a287f40, 0xe287f48, 0x51607f48, 0x7f684068, 0x77784068, 0x77704078, 0x11607f68, 0xfbd80118, 0xfde80128, 0xfce801a8, 0xfee80228, 0x7f682260, 0xf1503398, 0x75703708, 0x5e48eca0, 0x77786008, 0x7f486028, 0xe8e801e8, 0x77780248, 0x5386248]

theorem n5a77 : Node false ends5 0x75703708 := by
  exact last_node (by decide +kernel)

theorem n5a5 : Node false ends5 0xbb88f1d0 := by
  exact last_node (by decide +kernel)

theorem n5a18 : Node false ends5 0xfbd808d8 := by
  exact last_node (by decide +kernel)

theorem n5a23 : Node false ends5 0x77782038 := by
  exact last_node (by decide +kernel)

theorem n5a19 : Node false ends5 0x77782270 := by
  exact last_node (by decide +kernel)

theorem n5a16 : Node false ends5 0x71207f68 := by
  exact last_node (by decide +kernel)

theorem n5a11 : Node false ends5 0xfbd840d8 := by
  exact last_node (by decide +kernel)

theorem n5a0 : Node false ends5 0xfde04548 := by
  exact last_node (by decide +kernel)

theorem n5a6 : Node false ends5 0xfbd8e088 := by
  exact last_node (by decide +kernel)

theorem n5a1 : Node false ends5 0xfbd0b888 := by
  exact last_node (by decide +kernel)

theorem n5a4 : Node false ends5 0xddc0f8a8 := by
  exact last_node (by decide +kernel)

theorem n5a2 : Node false ends5 0x1d087f68 := by
  exact last_node (by decide +kernel)

theorem n5a3 : Node false ends5 0xfde84d08 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a7 : Node false ends5 0x12dc5fd := by
  apply step 0 1 4 ![(0xbb88f1d0, 0x4b18a), (0xfde04548, 0x8cab9), (0xfbd8e088, 0xa9b0c), (0xfbd0b888, 0x9abc8), (0xddc0f8a8, 0x2b1c8), (0xfbd0b888, 0x1cba8), (0x1d087f68, 0x3c0a9), (0xfde84d08, 0xc81b2)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a5
    · exact n5a0
    · exact n5a6
    · exact n5a1
    · exact n5a4
    · exact n5a1
    · exact n5a2
    · exact n5a3

theorem n5a8 : Node false ends5 0xfbd880d8 := by
  exact last_node (by decide +kernel)

theorem n5a9 : Node false ends5 0xfbc8a098 := by
  exact last_node (by decide +kernel)

theorem n5a10 : Node false ends5 0xfde8c0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a12 : Node false ends5 0x13d8ddd := by
  apply step 0 2 4 ![(0xfbd840d8, 0x10b4a), (0x12dc5fd, 0x39a4), (0xbb88f1d0, 0xcab01), (0xddc0f8a8, 0xcab89), (0xfbd880d8, 0xb2c10), (0xfbd880d8, 0xc1b8a), (0xfbc8a098, 0xa8b1c), (0xfde8c0a8, 0xc1ba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a11
    · exact n5a7
    · exact n5a5
    · exact n5a4
    · exact n5a8
    · exact n5a8
    · exact n5a9
    · exact n5a10

theorem n5a13 : Node false ends5 0x74107778 := by
  exact last_node (by decide +kernel)

theorem n5a14 : Node false ends5 0x7210fbd8 := by
  exact last_node (by decide +kernel)

theorem n5a15 : Node false ends5 0xd840fee8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a17 : Node false ends5 0x11b95bf := by
  apply step 1 2 3 ![(0x71207f68, 0xcb9a), (0xfbd840d8, 0xc2983), (0x13d8ddd, 0x14283), (0x74107778, 0x4a903), (0x12dc5fd, 0x340a1), (0x7210fbd8, 0x4b920), (0xddc0f8a8, 0xcab9), (0xd840fee8, 0x1cba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a16
    · exact n5a11
    · exact n5a12
    · exact n5a13
    · exact n5a7
    · exact n5a14
    · exact n5a4
    · exact n5a15

theorem n5a21 : Node false ends5 0xfbd80118 := by
  exact last_node (by decide +kernel)

theorem n5a22 : Node false ends5 0x3a287f40 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a24 : Node false ends5 0x12cf1e4 := by
  apply step 0 1 4 ![(0x77782038, 0x2cb98), (0x77782270, 0xb1842), (0xfbd808d8, 0xb4298), (0x11b95bf, 0x3014a), (0xfbd808d8, 0x20c1b), (0xfbd808d8, 0xc2183), (0xfbd80118, 0xc1238), (0x3a287f40, 0xacb98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a23
    · exact n5a19
    · exact n5a18
    · exact n5a17
    · exact n5a18
    · exact n5a18
    · exact n5a21
    · exact n5a22

set_option maxHeartbeats 2000000 in
theorem n5a20 : Node false ends5 0x7bacf := by
  apply step 0 1 2 ![(0x11b95bf, 0x48923), (0xfbd808d8, 0xc2b10), (0x71207f68, 0x40b29), (0x7210fbd8, 0x39c8a), (0xfbd808d8, 0xa9bc0), (0x77782270, 0xc1a38), (0xfbd840d8, 0xc0a93), (0xfbd8e088, 0xc9ab8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a17
    · exact n5a18
    · exact n5a16
    · exact n5a14
    · exact n5a18
    · exact n5a19
    · exact n5a11
    · exact n5a6

set_option maxHeartbeats 2000000 in
theorem n5a25 : Node false ends5 0x13dcddd := by
  apply step 0 2 3 ![(0x12cf1e4, 0x43120), (0xfbd840d8, 0xc18b2), (0xfbd808d8, 0xa8b1c), (0x12dc5fd, 0x29b4), (0x7bacf, 0x394a8), (0x12dc5fd, 0x39a4), (0x13d8ddd, 0x43210), (0x11b95bf, 0x30249)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a24
    · exact n5a11
    · exact n5a18
    · exact n5a7
    · exact n5a20
    · exact n5a7
    · exact n5a12
    · exact n5a17

theorem n5a26 : Node false ends5 0x5310fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a27 : Node false ends5 0x11bd35f := by
  apply step 0 1 3 ![(0xfbd840d8, 0xa0c39), (0x71207f68, 0x48a31), (0xfbd840d8, 0xc39a0), (0x13dcddd, 0x143a0), (0x5310fbd8, 0x3ca98), (0x5310fbd8, 0x4b821), (0x13dcddd, 0x14382), (0xfbd8e088, 0xc89ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a11
    · exact n5a16
    · exact n5a11
    · exact n5a25
    · exact n5a26
    · exact n5a26
    · exact n5a25
    · exact n5a6

set_option maxHeartbeats 2000000 in
theorem n5a28 : Node false ends5 0x11bb35f := by
  apply step 0 1 2 ![(0xfbd8e088, 0xb0c29), (0x11bd35f, 0x42301), (0x71207f68, 0x49b20), (0x7210fbd8, 0x48932), (0x13dcddd, 0x240b1), (0x11bd35f, 0x43210), (0x7210fbd8, 0x4a930), (0xfbd8e088, 0xc89ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a6
    · exact n5a27
    · exact n5a16
    · exact n5a14
    · exact n5a25
    · exact n5a27
    · exact n5a14
    · exact n5a6

theorem n5a33 : Node false ends5 0x3a08fbd8 := by
  exact last_node (by decide +kernel)

theorem n5a35 : Node false ends5 0x1b10fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a36 : Node false ends5 0x11fa24e := by
  apply step 0 1 2 ![(0x13dcddd, 0x839c2), (0x11bd35f, 0x42301), (0x11bb35f, 0x43210), (0x3a08fbd8, 0x1ba0c), (0x3a08fbd8, 0x8bc9a), (0x1b10fbd8, 0x3a184), (0x11bd35f, 0x823c1), (0x11bb35f, 0x3182c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a25
    · exact n5a27
    · exact n5a28
    · exact n5a33
    · exact n5a33
    · exact n5a35
    · exact n5a27
    · exact n5a28

theorem n5a34 : Node false ends5 0xac20fee8 := by
  exact last_node (by decide +kernel)

theorem n5a29 : Node false ends5 0xfce8a980 := by
  exact last_node (by decide +kernel)

theorem n5a30 : Node false ends5 0x7110fbd8 := by
  exact last_node (by decide +kernel)

theorem n5a31 : Node false ends5 0xfee8e088 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a32 : Node false ends5 0x11787f7 := by
  apply step 0 1 3 ![(0x11bb35f, 0x23948), (0x11bd35f, 0x41203), (0x11bd35f, 0x40213), (0xfce8a980, 0x8cab9), (0x11bb35f, 0x42130), (0x7110fbd8, 0x48b21), (0x7110fbd8, 0x49b20), (0xfee8e088, 0x9a8bc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a28
    · exact n5a27
    · exact n5a27
    · exact n5a29
    · exact n5a28
    · exact n5a30
    · exact n5a30
    · exact n5a31

set_option maxHeartbeats 2000000 in
theorem n5a37 : Node false ends5 0x11fb35f := by
  apply step 0 1 4 ![(0x11fa24e, 0x43210), (0x3a08fbd8, 0x38a1c), (0x3a08fbd8, 0x29b0c), (0xac20fee8, 0x9bca), (0x7bacf, 0x43289), (0x11bd35f, 0x42301), (0x11bb35f, 0x43210), (0x11787f7, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a36
    · exact n5a33
    · exact n5a33
    · exact n5a34
    · exact n5a20
    · exact n5a27
    · exact n5a28
    · exact n5a32

theorem n5a38 : Node false ends5 0xfbd81350 := by
  exact last_node (by decide +kernel)

theorem n5a39 : Node false ends5 0xfbd82098 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a40 : Node false ends5 0x12fc5dd := by
  apply step 0 1 2 ![(0x11fb35f, 0x34920), (0x13dcddd, 0x43210), (0xfbd840d8, 0xc2b98), (0x3a08fbd8, 0x3892c), (0xfbd81350, 0xb1a40), (0xfbd0b888, 0xa8b1c), (0xfbd82098, 0xa8b1c), (0xddc0f8a8, 0x9ba8c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a37
    · exact n5a25
    · exact n5a11
    · exact n5a33
    · exact n5a38
    · exact n5a1
    · exact n5a39
    · exact n5a4

theorem n5a44 : Node false ends5 0x7f684068 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a41 : Node false ends5 0x12d8dfd := by
  apply step 0 1 4 ![(0x12fc5dd, 0x23489), (0x13dcddd, 0x43210), (0xfbd8e088, 0xa9b0c), (0x11fb35f, 0x32049), (0xddc0f8a8, 0xbc1a), (0xfbd8e088, 0xc1b8a), (0xfbd82098, 0xc1b8a), (0xfbd880d8, 0xc1b8a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a40
    · exact n5a25
    · exact n5a6
    · exact n5a37
    · exact n5a4
    · exact n5a6
    · exact n5a39
    · exact n5a8

theorem n5a42 : Node false ends5 0xfec8e0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a43 : Node false ends5 0x11b93df := by
  apply step 0 2 3 ![(0x11fb35f, 0x1384a), (0x12fc5dd, 0x143a0), (0x12fc5dd, 0x14382), (0x11fb35f, 0x43210), (0x12d8dfd, 0x341a0), (0x5310fbd8, 0x4b821), (0xddc0f8a8, 0xcba9), (0xfec8e0a8, 0x98cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a37
    · exact n5a40
    · exact n5a40
    · exact n5a37
    · exact n5a41
    · exact n5a26
    · exact n5a4
    · exact n5a42

set_option maxHeartbeats 2000000 in
theorem n5a45 : Node false ends5 0x119f2d8 := by
  apply step 0 2 3 ![(0x13dcddd, 0x41328), (0x12fc5dd, 0xb49a), (0x12fc5dd, 0x41328), (0x77782038, 0xc290b), (0x7f684068, 0xc2b90), (0x12fc5dd, 0x40329), (0x11b93df, 0x1384a), (0x12d8dfd, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a25
    · exact n5a40
    · exact n5a40
    · exact n5a23
    · exact n5a44
    · exact n5a40
    · exact n5a43
    · exact n5a41

set_option maxHeartbeats 2000000 in
theorem n5a46 : Node false ends5 0x12fcddd := by
  apply step 0 2 3 ![(0x119f2d8, 0x42138), (0x13dcddd, 0x43210), (0xfbd808d8, 0xa8b1c), (0xfbd8e088, 0xab8c1), (0x7bacf, 0x3498a), (0x12fc5dd, 0x43210), (0x12d8dfd, 0x23489), (0x11b93df, 0x32049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a45
    · exact n5a25
    · exact n5a18
    · exact n5a6
    · exact n5a20
    · exact n5a40
    · exact n5a41
    · exact n5a43

set_option maxHeartbeats 2000000 in
theorem n5a47 : Node false ends5 0x18bf0fb := by
  apply step 0 1 3 ![(0xbb88f1d0, 0x3c0a9), (0xfbd808d8, 0xc28b1), (0xfbd808d8, 0xc29b0), (0x12fcddd, 0x40123), (0x7110fbd8, 0x3c0a9), (0xbb88f1d0, 0x8cba9), (0x3a08fbd8, 0x3c0a9), (0xfbd840d8, 0xb0c9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a5
    · exact n5a18
    · exact n5a18
    · exact n5a46
    · exact n5a30
    · exact n5a5
    · exact n5a33
    · exact n5a11

theorem n5a48 : Node false ends5 0xfde820e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a49 : Node false ends5 0x18bf2ba := by
  apply step 0 2 3 ![(0x18bf0fb, 0x4821b), (0x12fcddd, 0xa1b04), (0xfbd81350, 0xc0932), (0x12fcddd, 0x41328), (0xfde820e8, 0xc209b), (0x18bf0fb, 0x43210), (0x12fcddd, 0x138a4), (0x13dcddd, 0x34201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a47
    · exact n5a46
    · exact n5a38
    · exact n5a46
    · exact n5a48
    · exact n5a47
    · exact n5a46
    · exact n5a25

theorem n5a50 : Node false ends5 0xfbd8d840 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a51 : Node false ends5 0x11f939b := by
  apply step 0 2 3 ![(0x12fcddd, 0x14382), (0x18bf2ba, 0x13a48), (0x18bf2ba, 0x1384a), (0x18bf0fb, 0x1284b), (0xfbd880d8, 0xba9c0), (0x18bf0fb, 0x1384a), (0xfbd0b888, 0xa9b0c), (0xfbd8d840, 0xba9c0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a46
    · exact n5a49
    · exact n5a49
    · exact n5a47
    · exact n5a8
    · exact n5a47
    · exact n5a1
    · exact n5a50

set_option maxHeartbeats 2000000 in
theorem n5a52 : Node false ends5 0x12dcdad := by
  apply step 0 1 4 ![(0x18bf2ba, 0x24831), (0x18bf0fb, 0x2983c), (0x12fcddd, 0x23489), (0xfde820e8, 0x8cba9), (0x11f939b, 0x34920), (0xfde820e8, 0xa8cb1), (0xfbd880d8, 0xc1ab0), (0x18bf0fb, 0x24831)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a49
    · exact n5a47
    · exact n5a46
    · exact n5a48
    · exact n5a51
    · exact n5a48
    · exact n5a8
    · exact n5a47

set_option maxHeartbeats 2000000 in
theorem n5a53 : Node false ends5 0x189f2d8 := by
  apply step 0 2 3 ![(0x12dcdad, 0x9b40a), (0x18bf2ba, 0xab10c), (0x18bf2ba, 0x8b12c), (0x12fcddd, 0x41328), (0x7f684068, 0xc2b09), (0x18bf2ba, 0x43201), (0x11f939b, 0x1384a), (0x12dcdad, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a52
    · exact n5a49
    · exact n5a49
    · exact n5a46
    · exact n5a44
    · exact n5a49
    · exact n5a51
    · exact n5a52

set_option maxHeartbeats 2000000 in
theorem n5a54 : Node false ends5 0x18bf2fa := by
  apply step 0 1 3 ![(0x18bf0fb, 0x84b12), (0x189f2d8, 0x43210), (0x18bf2ba, 0x43210), (0x12fcddd, 0x41328), (0x12fcddd, 0xa3814), (0x18bf0fb, 0x43210), (0x11f939b, 0x1384a), (0x12dcdad, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a47
    · exact n5a53
    · exact n5a49
    · exact n5a46
    · exact n5a46
    · exact n5a47
    · exact n5a51
    · exact n5a52

theorem n5a57 : Node false ends5 0x77780248 := by
  exact last_node (by decide +kernel)

theorem n5a55 : Node false ends5 0xe840fde8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a56 : Node false ends5 0x1b2f3f := by
  apply step 0 1 3 ![(0x18bf2fa, 0x82b1c), (0x12fcddd, 0x34289), (0x12fcddd, 0x182b4), (0x18bf2fa, 0x12b8c), (0x12fcddd, 0x38492), (0x18bf2fa, 0x3498a), (0x11fb35f, 0x83142), (0xe840fde8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a54
    · exact n5a46
    · exact n5a46
    · exact n5a54
    · exact n5a46
    · exact n5a54
    · exact n5a37
    · exact n5a55

set_option maxHeartbeats 2000000 in
theorem n5a58 : Node false ends5 0x198f2d8 := by
  apply step 1 2 4 ![(0x18bf2fa, 0xa9c0b), (0x12fcddd, 0xa18c3), (0x77780248, 0x1bca8), (0x12fcddd, 0x3140a), (0x1b2f3f, 0x43a89), (0x11fb35f, 0x14a38), (0x18bf2fa, 0x492b0), (0x12fcddd, 0x41328)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a54
    · exact n5a46
    · exact n5a57
    · exact n5a46
    · exact n5a56
    · exact n5a37
    · exact n5a54
    · exact n5a46

set_option maxHeartbeats 2000000 in
theorem n5a59 : Node false ends5 0x198f3d8 := by
  apply step 0 2 4 ![(0x198f2d8, 0x43210), (0x18bf2fa, 0xa93c), (0x11fb35f, 0x1384a), (0x12fcddd, 0x3140a), (0x12fcddd, 0x8a41b), (0x1b10fbd8, 0x42301), (0x12fcddd, 0x9b40a), (0xfbd80118, 0xc3210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a58
    · exact n5a54
    · exact n5a37
    · exact n5a46
    · exact n5a46
    · exact n5a35
    · exact n5a46
    · exact n5a21

set_option maxHeartbeats 2000000 in
theorem n5a60 : Node false ends5 0x79adf := by
  apply step 1 2 3 ![(0x198f3d8, 0x42103), (0xfde820e8, 0xc092b), (0x12fcddd, 0x249b8), (0x18bf0fb, 0x24b89), (0xfde820e8, 0xbac81), (0x11fb35f, 0x41230), (0x3a08fbd8, 0x4b10a), (0xfec8e0a8, 0x98bac)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a59
    · exact n5a48
    · exact n5a46
    · exact n5a47
    · exact n5a48
    · exact n5a37
    · exact n5a33
    · exact n5a42

set_option maxHeartbeats 2000000 in
theorem n5a61 : Node false ends5 0x1aecfee := by
  apply step 0 2 3 ![(0x18bf0fb, 0x84b21), (0x198f3d8, 0x43120), (0x13dcddd, 0x829b4), (0x79adf, 0x2490b), (0x1b2f3f, 0x3489a), (0x18bf2fa, 0x34021), (0x11fb35f, 0x23849), (0x12fcddd, 0x32409)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a47
    · exact n5a59
    · exact n5a25
    · exact n5a60
    · exact n5a56
    · exact n5a54
    · exact n5a37
    · exact n5a46

set_option maxHeartbeats 2000000 in
theorem n5a62 : Node false ends5 0x1abcdaf := by
  apply step 1 2 4 ![(0x1aecfee, 0x3920c), (0x1aecfee, 0x814ba), (0xfbd81350, 0xacb98), (0x1aecfee, 0x281cb), (0x1aecfee, 0x439a0), (0xfbd808d8, 0xc1ab0), (0x5310fbd8, 0x2cb98), (0xfbd880d8, 0xc1ab0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a61
    · exact n5a61
    · exact n5a38
    · exact n5a61
    · exact n5a61
    · exact n5a18
    · exact n5a26
    · exact n5a8

set_option maxHeartbeats 2000000 in
theorem n5a63 : Node false ends5 0x18bf1fb := by
  apply step 0 1 3 ![(0x1aecfee, 0x4812b), (0x1abcdaf, 0x43021), (0x1abcdaf, 0x43120), (0x1abcdaf, 0x4132), (0x1abcdaf, 0x84312), (0xbb88f1d0, 0xabc89), (0x3a08fbd8, 0x3c0a9), (0xfbd840d8, 0xb0c9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a61
    · exact n5a62
    · exact n5a62
    · exact n5a62
    · exact n5a62
    · exact n5a5
    · exact n5a33
    · exact n5a11

set_option maxHeartbeats 2000000 in
theorem n5a64 : Node false ends5 0x11fb1bf := by
  apply step 0 1 4 ![(0x18bf1fb, 0x31a84), (0x18bf1fb, 0x394a), (0x18bf1fb, 0x1384a), (0x1aecfee, 0x1248b), (0x18bf1fb, 0x34a89), (0x1abcdaf, 0x314a8), (0x7210fbd8, 0x4b920), (0x7110fbd8, 0x4b920)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a63
    · exact n5a63
    · exact n5a63
    · exact n5a61
    · exact n5a63
    · exact n5a62
    · exact n5a14
    · exact n5a30

set_option maxHeartbeats 2000000 in
theorem n5a65 : Node false ends5 0x11bf1fb := by
  apply step 0 1 3 ![(0x18bf1fb, 0x41283), (0x18bf1fb, 0x4932), (0x18bf1fb, 0x14832), (0x1aecfee, 0x1a0bc), (0x11fb1bf, 0x34a10), (0x1abcdaf, 0x41328), (0xfde84d08, 0xc92b0), (0x11fb1bf, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a63
    · exact n5a63
    · exact n5a63
    · exact n5a61
    · exact n5a64
    · exact n5a62
    · exact n5a3
    · exact n5a64

set_option maxHeartbeats 2000000 in
theorem n5a66 : Node false ends5 0x1abcdef := by
  apply step 0 2 3 ![(0x18bf1fb, 0x84b21), (0x18bf1fb, 0x43102), (0x1abcdaf, 0x43210), (0x11bf1fb, 0x42138), (0x1aecfee, 0x3920c), (0x18bf1fb, 0x34021), (0x11fb1bf, 0x23849), (0x11bf1fb, 0x32049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a63
    · exact n5a63
    · exact n5a62
    · exact n5a65
    · exact n5a61
    · exact n5a63
    · exact n5a64
    · exact n5a65

theorem n5a80 : Node false ends5 0x3a10fbd8 := by
  exact last_node (by decide +kernel)

theorem n5a70 : Node false ends5 0x7f682260 := by
  exact last_node (by decide +kernel)

theorem n5a75 : Node false ends5 0xfaa80ce8 := by
  exact last_node (by decide +kernel)

theorem n5a72 : Node false ends5 0xfbd8e240 := by
  exact last_node (by decide +kernel)

theorem n5a67 : Node false ends5 0xfbd0a8c8 := by
  exact last_node (by decide +kernel)

theorem n5a68 : Node false ends5 0xfbd8a0c8 := by
  exact last_node (by decide +kernel)

theorem n5a69 : Node false ends5 0xfec8a2e0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a71 : Node false ends5 0x12f753f := by
  apply step 0 1 4 ![(0x7f682260, 0xabc89), (0x1aecfee, 0x301ac), (0x1abcdef, 0x3120c), (0xfbd0a8c8, 0xc89ba), (0x1abcdef, 0x341a8), (0x1aecfee, 0x4218b), (0xfbd8a0c8, 0xc89ba), (0xfec8a2e0, 0xa89bc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a70
    · exact n5a61
    · exact n5a66
    · exact n5a67
    · exact n5a66
    · exact n5a61
    · exact n5a68
    · exact n5a69

theorem n5a73 : Node false ends5 0xfe88e2e0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a74 : Node false ends5 0x11babfb := by
  apply step 1 2 3 ![(0x3a287f40, 0x8cba9), (0x1abcdef, 0x143a0), (0x1aecfee, 0x42309), (0xfbd8e240, 0xa9c0b), (0x12f753f, 0x14832), (0xfbd8e240, 0xb9c0a), (0x12f753f, 0x41238), (0xfe88e2e0, 0xc9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a22
    · exact n5a66
    · exact n5a61
    · exact n5a72
    · exact n5a71
    · exact n5a72
    · exact n5a71
    · exact n5a73

set_option maxHeartbeats 2000000 in
theorem n5a76 : Node false ends5 0x11b57df := by
  apply step 1 2 3 ![(0xfaa80ce8, 0x1ba8c), (0x1aecfee, 0x4138a), (0x1abcdef, 0x24398), (0x1aecfee, 0x2039c), (0x11babfb, 0x3094a), (0x12f753f, 0x42130), (0x11babfb, 0x23049), (0xfec8e0a8, 0x98cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a75
    · exact n5a61
    · exact n5a66
    · exact n5a61
    · exact n5a74
    · exact n5a71
    · exact n5a74
    · exact n5a42

set_option maxHeartbeats 2000000 in
theorem n5a78 : Node false ends5 0x12c757c := by
  apply step 0 1 4 ![(0x75703708, 0x21034), (0x7f682260, 0x8cb9a), (0x11b57df, 0x12384), (0x12f753f, 0x34012), (0x12f753f, 0x439a0), (0x1abcdef, 0x40923), (0x11babfb, 0x41238), (0x11b57df, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a77
    · exact n5a70
    · exact n5a76
    · exact n5a71
    · exact n5a71
    · exact n5a66
    · exact n5a74
    · exact n5a76

set_option maxHeartbeats 2000000 in
theorem n5a79 : Node false ends5 0x12f757f := by
  apply step 1 2 3 ![(0x12c757c, 0x43210), (0x11b57df, 0x104a3), (0x1aecfee, 0x4218b), (0x12f753f, 0x43210), (0x1abcdef, 0x4318a), (0x11babfb, 0x3104a), (0x1aecfee, 0x301ac), (0x11b57df, 0x31402)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a78
    · exact n5a76
    · exact n5a61
    · exact n5a71
    · exact n5a66
    · exact n5a74
    · exact n5a61
    · exact n5a76

set_option maxHeartbeats 2000000 in
theorem n5a81 : Node false ends5 0x12dd1fd := by
  apply step 0 1 4 ![(0x1abcdef, 0x932c0), (0x77782270, 0xbac09), (0x3a10fbd8, 0x1bc8a), (0x12f757f, 0x34012), (0xfde820e8, 0xc8b21), (0x1abcdef, 0x40329), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a66
    · exact n5a19
    · exact n5a80
    · exact n5a79
    · exact n5a48
    · exact n5a66
    · exact n5a61
    · exact n5a79

set_option maxHeartbeats 2000000 in
theorem n5a82 : Node false ends5 0x12db1fd := by
  apply step 0 1 4 ![(0x3a10fbd8, 0x30a1c), (0x12dd1fd, 0x43210), (0x3a10fbd8, 0x1bc8a), (0x12f757f, 0x34012), (0x1abcdef, 0xa3401), (0x1abcdef, 0x43021), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a80
    · exact n5a81
    · exact n5a80
    · exact n5a79
    · exact n5a66
    · exact n5a66
    · exact n5a61
    · exact n5a79

set_option maxHeartbeats 2000000 in
theorem n5a83 : Node false ends5 0x11bb5bb := by
  apply step 1 2 3 ![(0x1aecfee, 0x43021), (0x12f757f, 0x4130a), (0x12db1fd, 0x14823), (0x1aecfee, 0x1248b), (0x12dd1fd, 0x34a01), (0x12dd1fd, 0x138a4), (0x12f757f, 0x41328), (0x12f757f, 0x13240)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a61
    · exact n5a79
    · exact n5a82
    · exact n5a61
    · exact n5a81
    · exact n5a81
    · exact n5a79
    · exact n5a79

set_option maxHeartbeats 2000000 in
theorem n5a84 : Node false ends5 0x12cf1ec := by
  apply step 0 1 4 ![(0x75703708, 0x2bc98), (0x12dd1fd, 0x43210), (0x12db1fd, 0x43210), (0x11bb5bb, 0x3014a), (0x1abcdef, 0x9a4b0), (0x12db1fd, 0x492b0), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a77
    · exact n5a81
    · exact n5a82
    · exact n5a83
    · exact n5a66
    · exact n5a82
    · exact n5a61
    · exact n5a79

set_option maxHeartbeats 2000000 in
theorem n5a85 : Node false ends5 0x12df1fd := by
  apply step 0 1 3 ![(0x12cf1ec, 0x43210), (0x12db1fd, 0x40293), (0x1abcdef, 0x43120), (0x12dd1fd, 0x41230), (0x11bb5bb, 0x3984a), (0x12dd1fd, 0x43210), (0x12db1fd, 0x43210), (0x11bb5bb, 0x3014a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a84
    · exact n5a82
    · exact n5a66
    · exact n5a81
    · exact n5a83
    · exact n5a81
    · exact n5a82
    · exact n5a83

set_option maxHeartbeats 2000000 in
theorem n5a86 : Node false ends5 0x18bd1af := by
  apply step 0 1 2 ![(0x12df1fd, 0x84b9a), (0x1abcdef, 0x34012), (0x1abcdef, 0x43120), (0x12df1fd, 0x14a38), (0x1abcdef, 0x43210), (0x1b10fbd8, 0x2cb98), (0x3a10fbd8, 0x4b920), (0x12df1fd, 0x24b10)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a85
    · exact n5a66
    · exact n5a66
    · exact n5a85
    · exact n5a66
    · exact n5a35
    · exact n5a80
    · exact n5a85

set_option maxHeartbeats 2000000 in
theorem n5a87 : Node false ends5 0x13d8dad := by
  apply step 0 1 4 ![(0x18bd1af, 0x32948), (0x1abcdef, 0x32948), (0xfbd0b888, 0x9bac0), (0x12df1fd, 0x3a94), (0x12f757f, 0x84239), (0x12f757f, 0x40239), (0x12df1fd, 0x43120), (0x1abcdef, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a86
    · exact n5a66
    · exact n5a1
    · exact n5a85
    · exact n5a79
    · exact n5a79
    · exact n5a85
    · exact n5a66

theorem n5a89 : Node false ends5 0xf1503398 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a90 : Node false ends5 0x183df90 := by
  apply step 0 2 3 ![(0x12f757f, 0xb8a14), (0x13d8dad, 0x9042b), (0x18bd1af, 0x24983), (0x12df1fd, 0xb1ca8), (0xf1503398, 0x1204b), (0x18bd1af, 0x1a4b0), (0x13d8dad, 0x8142b), (0xf1503398, 0x3ac10)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a79
    · exact n5a87
    · exact n5a86
    · exact n5a85
    · exact n5a89
    · exact n5a86
    · exact n5a87
    · exact n5a89

set_option maxHeartbeats 2000000 in
theorem n5a88 : Node false ends5 0x11bd39b := by
  apply step 0 2 3 ![(0x12df1fd, 0x41238), (0x12df1fd, 0x49ba), (0x18bd1af, 0x41238), (0x1abcdef, 0x41238), (0x13d8dad, 0x341a0), (0x1abcdef, 0x41328), (0x12f757f, 0x14832), (0x12f757f, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a85
    · exact n5a85
    · exact n5a86
    · exact n5a66
    · exact n5a87
    · exact n5a66
    · exact n5a79
    · exact n5a79

set_option maxHeartbeats 2000000 in
theorem n5a91 : Node false ends5 0x7b1cf := by
  apply step 0 1 2 ![(0x11bd39b, 0x48932), (0x11bd39b, 0x40239), (0x13d8dad, 0x84312), (0xfde820e8, 0xc2b98), (0x12df1fd, 0x34a18), (0x12df1fd, 0x24903), (0x11bd39b, 0x41023), (0x12df1fd, 0x24b98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a88
    · exact n5a88
    · exact n5a87
    · exact n5a48
    · exact n5a85
    · exact n5a85
    · exact n5a88
    · exact n5a85

set_option maxHeartbeats 2000000 in
theorem n5a92 : Node false ends5 0x18bf1f5 := by
  apply step 0 1 3 ![(0x183df90, 0x42839), (0x1abcdef, 0x43021), (0x1abcdef, 0x1a38c), (0x12f757f, 0x1a430), (0x7b1cf, 0x34a89), (0x18bd1af, 0x34012), (0x13d8dad, 0x1348a), (0x11bd39b, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a90
    · exact n5a66
    · exact n5a66
    · exact n5a79
    · exact n5a91
    · exact n5a86
    · exact n5a87
    · exact n5a88

set_option maxHeartbeats 2000000 in
theorem n5a93 : Node false ends5 0x13d89b9 := by
  apply step 0 2 4 ![(0x1abcdef, 0x93c02), (0x18bf1f5, 0x1384a), (0x18bf1f5, 0x23849), (0x3a10fbd8, 0x28b1c), (0x18bf1f5, 0x8413a), (0x1abcdef, 0x4031a), (0x1aecfee, 0x42318), (0x12f757f, 0x40239)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a66
    · exact n5a92
    · exact n5a92
    · exact n5a80
    · exact n5a92
    · exact n5a66
    · exact n5a61
    · exact n5a79

set_option maxHeartbeats 2000000 in
theorem n5a94 : Node false ends5 0x1a9ccb8 := by
  apply step 0 2 3 ![(0x12df1fd, 0x84b12), (0x18bf1f5, 0x4138a), (0x18bf1f5, 0x82b94), (0x13d89b9, 0x42031), (0x3a10fbd8, 0x82b1c), (0x18bf1f5, 0x34021), (0xf1503398, 0x2cb98), (0x1aecfee, 0x23490)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a85
    · exact n5a92
    · exact n5a92
    · exact n5a93
    · exact n5a80
    · exact n5a92
    · exact n5a89
    · exact n5a61

set_option maxHeartbeats 2000000 in
theorem n5a95 : Node false ends5 0x7b3c7 := by
  apply step 0 2 3 ![(0x13d89b9, 0x84312), (0x13d89b9, 0x249b8), (0x12f757f, 0x42318), (0x12df1fd, 0x42390), (0x12df1fd, 0x43281), (0x18bf1f5, 0x34a89), (0x18bf1f5, 0x24930), (0x12df1fd, 0x24903)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a93
    · exact n5a93
    · exact n5a79
    · exact n5a85
    · exact n5a85
    · exact n5a92
    · exact n5a92
    · exact n5a85

set_option maxHeartbeats 2000000 in
theorem n5a96 : Node false ends5 0x1a9cdb9 := by
  apply step 1 2 4 ![(0x1a9ccb8, 0x43210), (0x18bf1f5, 0x34021), (0x1abcdef, 0x2938c), (0x12f757f, 0x28341), (0x7b3c7, 0x4389a), (0x1abcdef, 0x43012), (0x13d89b9, 0x24398), (0x12df1fd, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a94
    · exact n5a92
    · exact n5a66
    · exact n5a79
    · exact n5a95
    · exact n5a66
    · exact n5a93
    · exact n5a85

set_option maxHeartbeats 2000000 in
theorem n5a97 : Node false ends5 0x3579bdf := by
  apply step 0 2 3 ![(0x1a9cdb9, 0x4130a), (0x18bf1f5, 0x4b21), (0x12df1fd, 0x24903), (0x1aecfee, 0x2049b), (0x12df1fd, 0x34812), (0x1aecfee, 0x3148a), (0x1abcdef, 0x23498), (0x12f757f, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a96
    · exact n5a92
    · exact n5a85
    · exact n5a61
    · exact n5a85
    · exact n5a61
    · exact n5a66
    · exact n5a79

theorem n5a106 : Node false ends5 0x77704078 := by
  exact last_node (by decide +kernel)

theorem n5a98 : Node false ends5 0x51607f48 := by
  exact last_node (by decide +kernel)

theorem n5a99 : Node false ends5 0x11607f68 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a100 : Node false ends5 0x12dd53d := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x51607f48, 0x48b12), (0x3579bdf, 0x3401a), (0x3579bdf, 0x13402), (0x7f682260, 0xc8b21), (0x3579bdf, 0x40231), (0x11607f68, 0x48b12), (0x3579bdf, 0x40132)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a98
    · exact n5a97
    · exact n5a97
    · exact n5a70
    · exact n5a97
    · exact n5a99
    · exact n5a97

theorem n5a101 : Node false ends5 0xfde80128 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a102 : Node false ends5 0x12cd5fc := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x12dd53d, 0x39a4), (0x3579bdf, 0x3401a), (0x12dd53d, 0x3a94), (0x3a10fbd8, 0x9cba8), (0x3579bdf, 0x94a3), (0xfde80128, 0xc812b), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a100
    · exact n5a97
    · exact n5a100
    · exact n5a80
    · exact n5a97
    · exact n5a101
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a103 : Node false ends5 0x13cd5fc := by
  apply step 0 1 4 ![(0x3579bdf, 0x34029), (0x12dd53d, 0x39a4), (0x3579bdf, 0x3401a), (0x12dd53d, 0x3a94), (0x12cd5fc, 0x43210), (0x3579bdf, 0x493a), (0x12cd5fc, 0x43120), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a100
    · exact n5a97
    · exact n5a100
    · exact n5a102
    · exact n5a97
    · exact n5a102
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a104 : Node false ends5 0x1b4fcc := by
  apply step 0 1 3 ![(0x13cd5fc, 0x92cb0), (0x13cd5fc, 0x43812), (0x13cd5fc, 0x23904), (0x3579bdf, 0x24130), (0x3579bdf, 0x32498), (0x3579bdf, 0x32049), (0x13cd5fc, 0x83412), (0x3579bdf, 0x32401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a103
    · exact n5a103
    · exact n5a103
    · exact n5a97
    · exact n5a97
    · exact n5a97
    · exact n5a103
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a105 : Node false ends5 0x12f6767 := by
  apply step 0 2 3 ![(0x3579bdf, 0x43218), (0x1b4fcc, 0x14a3), (0x3a10fbd8, 0x1ac0b), (0x13cd5fc, 0x24893), (0x3579bdf, 0x41328), (0x3579bdf, 0x13402), (0x3579bdf, 0x32140), (0xfbd8e088, 0xb9a8c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a104
    · exact n5a80
    · exact n5a103
    · exact n5a97
    · exact n5a97
    · exact n5a97
    · exact n5a6

theorem n5a107 : Node false ends5 0x77784068 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a108 : Node false ends5 0x12ddd2d := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x77704078, 0xc3a90), (0x12f6767, 0x42318), (0x12f6767, 0x34012), (0x77784068, 0xc81b2), (0x3579bdf, 0x40231), (0x77784068, 0xc3a90), (0x77782038, 0xc3a09)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a106
    · exact n5a105
    · exact n5a105
    · exact n5a107
    · exact n5a97
    · exact n5a107
    · exact n5a23

set_option maxHeartbeats 2000000 in
theorem n5a109 : Node false ends5 0x1b7c38 := by
  apply step 0 2 3 ![(0x3579bdf, 0x1482b), (0x12f6767, 0x4309a), (0x3579bdf, 0x12b48), (0x3579bdf, 0x214b0), (0x12f6767, 0x4318a), (0x12f6767, 0x24103), (0x3579bdf, 0x43281), (0x3579bdf, 0x24310)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a105
    · exact n5a97
    · exact n5a97
    · exact n5a105
    · exact n5a105
    · exact n5a97
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a110 : Node false ends5 0x1b7c7c := by
  apply step 0 1 3 ![(0x3579bdf, 0x40329), (0x12f6767, 0x4309a), (0x1b7c38, 0x43210), (0x13cd5fc, 0x4123), (0x3579bdf, 0x42318), (0x3579bdf, 0x24310), (0x3579bdf, 0x38a49), (0xfde820e8, 0xbac98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a105
    · exact n5a109
    · exact n5a103
    · exact n5a97
    · exact n5a97
    · exact n5a97
    · exact n5a48

set_option maxHeartbeats 2000000 in
theorem n5a111 : Node false ends5 0x13ddd3d := by
  apply step 0 2 3 ![(0x3579bdf, 0x1482b), (0x3579bdf, 0x104b2), (0x12ddd2d, 0x43210), (0x3579bdf, 0x42013), (0x1b7c7c, 0x349a0), (0x13cd5fc, 0x3a94), (0x3579bdf, 0x34029), (0x12f6767, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a97
    · exact n5a108
    · exact n5a97
    · exact n5a110
    · exact n5a103
    · exact n5a97
    · exact n5a105

theorem n5a112 : Node false ends5 0xe287f48 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a113 : Node false ends5 0x12c5dfc := by
  apply step 0 1 4 ![(0x13ddd3d, 0x30429), (0xe287f48, 0xc9ab), (0x13ddd3d, 0x24183), (0x13ddd3d, 0x39a4), (0x3579bdf, 0x39402), (0x3579bdf, 0x4092b), (0x3a287f40, 0xca9b), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a111
    · exact n5a112
    · exact n5a111
    · exact n5a111
    · exact n5a97
    · exact n5a97
    · exact n5a22
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a114 : Node false ends5 0x12c66ec := by
  apply step 0 2 3 ![(0x3579bdf, 0x43218), (0x12c5dfc, 0x4013a), (0x13ddd3d, 0x82b94), (0x13ddd3d, 0x249b0), (0x12c5dfc, 0x34102), (0x75703708, 0x21034), (0x12c5dfc, 0x42318), (0x3579bdf, 0x24839)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a97
    · exact n5a113
    · exact n5a111
    · exact n5a111
    · exact n5a113
    · exact n5a77
    · exact n5a113
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a115 : Node false ends5 0x12f66ee := by
  apply step 1 2 3 ![(0x12c66ec, 0x43210), (0x3579bdf, 0x43218), (0x13ddd3d, 0x24983), (0x7f682260, 0xabc89), (0x3579bdf, 0x84329), (0x12c5dfc, 0x34102), (0x3579bdf, 0x23948), (0xfaa80ce8, 0x9cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a114
    · exact n5a97
    · exact n5a111
    · exact n5a70
    · exact n5a97
    · exact n5a113
    · exact n5a97
    · exact n5a75

theorem n5a116 : Node false ends5 0xfdc0a8e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a117 : Node false ends5 0x1f6e13 := by
  apply step 0 1 4 ![(0x12f66ee, 0x42310), (0x12f66ee, 0x201bc), (0x12f66ee, 0x210bc), (0xfdc0a8e8, 0xba98c), (0x12f66ee, 0x48239), (0x13ddd3d, 0x40392), (0x13ddd3d, 0x41382), (0x12f66ee, 0x1240b)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a115
    · exact n5a115
    · exact n5a115
    · exact n5a116
    · exact n5a115
    · exact n5a111
    · exact n5a111
    · exact n5a115

set_option maxHeartbeats 2000000 in
theorem n5a118 : Node false ends5 0x11f99bb := by
  apply step 0 2 3 ![(0x1f6e13, 0x18432), (0x3579bdf, 0x43201), (0x13ddd3d, 0x24183), (0x3579bdf, 0x41230), (0x12f66ee, 0x43209), (0x3579bdf, 0x41320), (0xfdc0a8e8, 0xcba9), (0xfbd8d840, 0xba9c0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a117
    · exact n5a97
    · exact n5a111
    · exact n5a97
    · exact n5a115
    · exact n5a97
    · exact n5a116
    · exact n5a50

set_option maxHeartbeats 2000000 in
theorem n5a122 : Node false ends5 0x13f9898 := by
  apply step 0 2 3 ![(0x13ddd3d, 0x81ac3), (0x13ddd3d, 0x90ac3), (0x12f66ee, 0x42318), (0x11f99bb, 0x42310), (0x13ddd3d, 0x34092), (0x1b10fbd8, 0x1b284), (0x3579bdf, 0x3c892), (0x12f66ee, 0x23140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a111
    · exact n5a111
    · exact n5a115
    · exact n5a118
    · exact n5a111
    · exact n5a35
    · exact n5a97
    · exact n5a115

theorem n5a119 : Node false ends5 0xfce801a8 := by
  exact last_node (by decide +kernel)

theorem n5a120 : Node false ends5 0xe48fea8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a121 : Node false ends5 0x13f9595 := by
  apply step 1 2 3 ![(0x13ddd3d, 0x3a94), (0x11f99bb, 0x41302), (0x11f99bb, 0x42301), (0xfce801a8, 0x8c9ab), (0x13ddd3d, 0x340a1), (0xf1503398, 0x49b02), (0xf1503398, 0x4ab01), (0xe48fea8, 0xacb9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a111
    · exact n5a118
    · exact n5a118
    · exact n5a119
    · exact n5a111
    · exact n5a89
    · exact n5a89
    · exact n5a120

set_option maxHeartbeats 2000000 in
theorem n5a123 : Node false ends5 0x13f9d9d := by
  apply step 0 2 4 ![(0x13f9898, 0x43210), (0x13f9595, 0x43210), (0x3579bdf, 0x923c0), (0x3579bdf, 0x2301c), (0x1b7c7c, 0x43182), (0x3579bdf, 0x43201), (0x12f66ee, 0x42318), (0x11f99bb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a122
    · exact n5a121
    · exact n5a97
    · exact n5a97
    · exact n5a110
    · exact n5a97
    · exact n5a115
    · exact n5a118

set_option maxHeartbeats 2000000 in
theorem n5a124 : Node false ends5 0x183dd50 := by
  apply step 0 2 3 ![(0x77780248, 0xc3209), (0x13f9d9d, 0x9ba4), (0x13f9d9d, 0xcb09a), (0x13f9d9d, 0x2409b), (0x13f9d9d, 0x3409a), (0x13f9d9d, 0xc0ba9), (0x13ddd3d, 0x29340), (0x13f9d9d, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a57
    · exact n5a123
    · exact n5a123
    · exact n5a123
    · exact n5a123
    · exact n5a123
    · exact n5a111
    · exact n5a123

set_option maxHeartbeats 2000000 in
theorem n5a125 : Node false ends5 0x198fbd8 := by
  apply step 1 2 4 ![(0x13ddd3d, 0x90ab4), (0x3579bdf, 0x1483a), (0x183dd50, 0x902b4), (0x13f9d9d, 0x1843a), (0x13f9d9d, 0x8a41b), (0x1b10fbd8, 0xac8b1), (0x3579bdf, 0xb489a), (0xfbd80118, 0xc3210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a111
    · exact n5a97
    · exact n5a124
    · exact n5a123
    · exact n5a123
    · exact n5a35
    · exact n5a97
    · exact n5a21

set_option maxHeartbeats 2000000 in
theorem n5a126 : Node false ends5 0x1eeacc := by
  apply step 1 2 3 ![(0x13ddd3d, 0x839a4), (0x198fbd8, 0x42031), (0x3579bdf, 0x94328), (0x198fbd8, 0x98ac3), (0x13f9d9d, 0x839a4), (0x13ddd3d, 0x3a418), (0x198fbd8, 0x9cb82), (0x13f9d9d, 0x38249)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a111
    · exact n5a125
    · exact n5a97
    · exact n5a125
    · exact n5a123
    · exact n5a111
    · exact n5a125
    · exact n5a123

set_option maxHeartbeats 2000000 in
theorem n5a127 : Node false ends5 0x1a9dcf0 := by
  apply step 1 2 3 ![(0x75703708, 0xbc09a), (0x3579bdf, 0x40a31), (0x13f9d9d, 0x90ac3), (0x13ddd3d, 0x43210), (0x1eeacc, 0x43821), (0x198fbd8, 0xacb98), (0x1a9ccb8, 0x930c2), (0x13ddd3d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a77
    · exact n5a97
    · exact n5a123
    · exact n5a111
    · exact n5a126
    · exact n5a125
    · exact n5a94
    · exact n5a111

set_option maxHeartbeats 2000000 in
theorem n5a128 : Node false ends5 0x358bbf8 := by
  apply step 1 2 4 ![(0x1a9dcf0, 0xa8cb1), (0x13ddd3d, 0x138a4), (0x3579bdf, 0x31482), (0x13f9d9d, 0x31428), (0x3579bdf, 0x4a893), (0x3579bdf, 0xa148b), (0x198fbd8, 0x42039), (0x13f9d9d, 0x1843a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a127
    · exact n5a111
    · exact n5a97
    · exact n5a123
    · exact n5a97
    · exact n5a97
    · exact n5a125
    · exact n5a123

set_option maxHeartbeats 2000000 in
theorem n5a129 : Node false ends5 0x13fc5d5 := by
  apply step 0 1 2 ![(0x13f9d9d, 0x930c2), (0x3579bdf, 0x30492), (0x358bbf8, 0x39204), (0x3579bdf, 0x40312), (0x3579bdf, 0x32940), (0xfbd0b888, 0xa8b1c), (0x13f9d9d, 0x43210), (0xfde820e8, 0x8cba9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a123
    · exact n5a97
    · exact n5a128
    · exact n5a97
    · exact n5a97
    · exact n5a1
    · exact n5a123
    · exact n5a48

set_option maxHeartbeats 2000000 in
theorem n5a130 : Node false ends5 0x1a8cdf8 := by
  apply step 1 2 4 ![(0x75703708, 0xb1248), (0x13fc5d5, 0x3a94), (0x13fc5d5, 0xb89a4), (0x13f9d9d, 0x23489), (0x3579bdf, 0x4983a), (0x13f9d9d, 0xba489), (0x13f9d9d, 0x24938), (0x358bbf8, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a77
    · exact n5a129
    · exact n5a129
    · exact n5a123
    · exact n5a97
    · exact n5a123
    · exact n5a123
    · exact n5a128

set_option maxHeartbeats 2000000 in
theorem n5a131 : Node false ends5 0x1ace5ec := by
  apply step 0 1 4 ![(0x75703708, 0x21034), (0x358bbf8, 0x98b2c), (0x13f9d9d, 0x28439), (0x13ddd3d, 0x34102), (0x3579bdf, 0x49a83), (0x13f9d9d, 0x24983), (0x1a8cdf8, 0x4821b), (0x358bbf8, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a77
    · exact n5a128
    · exact n5a123
    · exact n5a111
    · exact n5a97
    · exact n5a123
    · exact n5a130
    · exact n5a128

set_option maxHeartbeats 2000000 in
theorem n5a132 : Node false ends5 0x1b3c1f := by
  apply step 0 1 3 ![(0x1ace5ec, 0x483a9), (0x1ace5ec, 0x4318a), (0x13ddd3d, 0x201b4), (0x13fc5d5, 0x34a90), (0x13fc5d5, 0x34892), (0x1ace5ec, 0x349a8), (0x13fc5d5, 0x24103), (0x3579bdf, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a131
    · exact n5a131
    · exact n5a111
    · exact n5a129
    · exact n5a129
    · exact n5a131
    · exact n5a129
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a133 : Node false ends5 0x1b3c3f := by
  apply step 0 1 3 ![(0x1ace5ec, 0x4310a), (0x1b3c1f, 0x43210), (0x1b3c1f, 0x43128), (0x13f9d9d, 0x24013), (0x3579bdf, 0x43281), (0x13fc5d5, 0x14283), (0x13fc5d5, 0x24103), (0x3579bdf, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a131
    · exact n5a132
    · exact n5a132
    · exact n5a123
    · exact n5a97
    · exact n5a129
    · exact n5a129
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a134 : Node false ends5 0x35abbfa := by
  apply step 1 2 3 ![(0x358bbf8, 0x43210), (0x13fc5d5, 0xa18b4), (0x1ace5ec, 0x42309), (0x3579bdf, 0x1482b), (0x1b3c3f, 0x34a89), (0x13ddd3d, 0x138a4), (0x3579bdf, 0x34128), (0x13f9d9d, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a128
    · exact n5a129
    · exact n5a131
    · exact n5a97
    · exact n5a133
    · exact n5a111
    · exact n5a97
    · exact n5a123

theorem n5a135 : Node false ends5 0xfea8c0e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a136 : Node false ends5 0x11b9bdf := by
  apply step 0 2 3 ![(0x35abbfa, 0x43210), (0x3579bdf, 0x4a103), (0x35abbfa, 0x2094b), (0x11b95bf, 0x42310), (0x35abbfa, 0x3184a), (0x3579bdf, 0x43012), (0xddc0f8a8, 0xcba9), (0xfea8c0e8, 0x98bca)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a134
    · exact n5a97
    · exact n5a134
    · exact n5a17
    · exact n5a134
    · exact n5a97
    · exact n5a4
    · exact n5a135

theorem n5a137 : Node false ends5 0x2e20fee8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a138 : Node false ends5 0x11b4bfb := by
  apply step 0 1 3 ![(0x11b9bdf, 0x24938), (0x35abbfa, 0x43128), (0xe48fea8, 0x1b8ca), (0x2e20fee8, 0x18abc), (0x11b9bdf, 0x43128), (0x35abbfa, 0x32049), (0x3579bdf, 0x34128), (0x2e20fee8, 0x1b8ac)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a136
    · exact n5a134
    · exact n5a120
    · exact n5a137
    · exact n5a136
    · exact n5a134
    · exact n5a97
    · exact n5a137

theorem n5a139 : Node false ends5 0xfee80228 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a140 : Node false ends5 0x176a7f := by
  apply step 1 2 3 ![(0x35abbfa, 0x43281), (0x11b4bfb, 0x41032), (0x11b4bfb, 0x42031), (0x11b4bfb, 0x42130), (0xfee80228, 0xb89ac), (0x2e20fee8, 0x398ac), (0x2e20fee8, 0x3a89c), (0x2e20fee8, 0x3c8a9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a134
    · exact n5a138
    · exact n5a138
    · exact n5a138
    · exact n5a139
    · exact n5a137
    · exact n5a137
    · exact n5a137

set_option maxHeartbeats 2000000 in
theorem n5a141 : Node false ends5 0x11b5bfb := by
  apply step 1 2 3 ![(0x35abbfa, 0x41382), (0x176a7f, 0x41302), (0x3579bdf, 0x43128), (0x2e20fee8, 0x1cb8a), (0x11b9bdf, 0x43128), (0x2e20fee8, 0x1b8ac), (0x11b4bfb, 0x43210), (0xfbd8d840, 0xcb9a0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a134
    · exact n5a140
    · exact n5a97
    · exact n5a137
    · exact n5a136
    · exact n5a137
    · exact n5a138
    · exact n5a50

set_option maxHeartbeats 2000000 in
theorem n5a142 : Node false ends5 0x1b7c7f := by
  apply step 0 1 3 ![(0x35abbfa, 0x4b281), (0x11b9bdf, 0x40329), (0x35abbfa, 0x40329), (0x11b5bfb, 0x40132), (0x3579bdf, 0x42318), (0x3579bdf, 0x24310), (0x11b9bdf, 0x41328), (0xfde820e8, 0xbac98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a134
    · exact n5a136
    · exact n5a134
    · exact n5a141
    · exact n5a97
    · exact n5a97
    · exact n5a136
    · exact n5a48

set_option maxHeartbeats 2000000 in
theorem n5a143 : Node false ends5 0x12f77af := by
  apply step 0 1 4 ![(0x35abbfa, 0x34120), (0x35abbfa, 0x2481b), (0x3579bdf, 0x21384), (0x3a10fbd8, 0x1ac0b), (0x3579bdf, 0x42183), (0x1b7c7f, 0x42301), (0x11b9bdf, 0x41238), (0x11b5bfb, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a134
    · exact n5a134
    · exact n5a97
    · exact n5a80
    · exact n5a97
    · exact n5a142
    · exact n5a136
    · exact n5a141

set_option maxHeartbeats 2000000 in
theorem n5a144 : Node false ends5 0x172f3f := by
  apply step 0 1 3 ![(0x12f77af, 0x2849b), (0x12f77af, 0x43021), (0x35abbfa, 0x40329), (0x12f77af, 0x43128), (0x12f77af, 0x41320), (0x12f77af, 0x43209), (0xd840fee8, 0x4ab90), (0x3579bdf, 0x3142)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a143
    · exact n5a143
    · exact n5a134
    · exact n5a143
    · exact n5a143
    · exact n5a143
    · exact n5a15
    · exact n5a97

set_option maxHeartbeats 2000000 in
theorem n5a145 : Node false ends5 0x1f3b3f := by
  apply step 0 2 3 ![(0x172f3f, 0x18432), (0x172f3f, 0x40123), (0x3579bdf, 0x12483), (0x12f77af, 0x13248), (0x12f77af, 0x42310), (0x3579bdf, 0x43102), (0x172f3f, 0x34218), (0x172f3f, 0x21340)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a144
    · exact n5a144
    · exact n5a97
    · exact n5a143
    · exact n5a143
    · exact n5a97
    · exact n5a144
    · exact n5a144

set_option maxHeartbeats 2000000 in
theorem n5a146 : Node false ends5 0x35bbbfb := by
  apply step 0 2 3 ![(0x35abbfa, 0x43210), (0x1b10fbd8, 0x49203), (0x1f3b3f, 0x42183), (0x35abbfa, 0x1384a), (0x12f77af, 0x3841a), (0x3579bdf, 0x3410a), (0x3579bdf, 0x34128), (0x12f77af, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a134
    · exact n5a35
    · exact n5a145
    · exact n5a134
    · exact n5a143
    · exact n5a97
    · exact n5a97
    · exact n5a143

set_option maxHeartbeats 2000000 in
theorem n5a147 : Node false ends5 0x13f8bbb := by
  apply step 0 2 4 ![(0xfde820e8, 0xcba9), (0x35bbbfb, 0x14238), (0xfbd0b888, 0x9bac0), (0x35bbbfb, 0x12c38), (0x35bbbfb, 0x34982), (0xfde820e8, 0xc0ba9), (0xfbd8e088, 0xa9b0c), (0xfdc0a8e8, 0xcba9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a48
    · exact n5a146
    · exact n5a1
    · exact n5a146
    · exact n5a146
    · exact n5a48
    · exact n5a6
    · exact n5a116

set_option maxHeartbeats 2000000 in
theorem n5a148 : Node false ends5 0x12fc1e5 := by
  apply step 0 1 4 ![(0x35bbbfb, 0x32490), (0x35bbbfb, 0x23498), (0x13f8bbb, 0x43210), (0x13f8bbb, 0x312c), (0x35bbbfb, 0x3418a), (0x13f8bbb, 0x24398), (0x35bbbfb, 0x134a8), (0x13f8bbb, 0xa031c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a146
    · exact n5a147
    · exact n5a147
    · exact n5a146
    · exact n5a147
    · exact n5a146
    · exact n5a147

set_option maxHeartbeats 2000000 in
theorem n5a149 : Node false ends5 0x1b74fc := by
  apply step 0 1 2 ![(0x35bbbfb, 0x341a0), (0x13f8bbb, 0x43092), (0x13f8bbb, 0x43182), (0x13f8bbb, 0x140ab), (0x13f8bbb, 0x2489b), (0x35bbbfb, 0x3492), (0x35bbbfb, 0x3401a), (0x35bbbfb, 0x3490a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a147
    · exact n5a147
    · exact n5a147
    · exact n5a147
    · exact n5a146
    · exact n5a146
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a150 : Node false ends5 0x1abcbfb := by
  apply step 0 2 3 ![(0x35bbbfb, 0x41382), (0x12fc1e5, 0x14a83), (0x35bbbfb, 0x24389), (0x1b74fc, 0x24903), (0x35bbbfb, 0x8413a), (0x35bbbfb, 0x41832), (0x13f8bbb, 0x23489), (0x35bbbfb, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a148
    · exact n5a146
    · exact n5a149
    · exact n5a146
    · exact n5a146
    · exact n5a147
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a151 : Node false ends5 0x12fc1aa := by
  apply step 0 1 4 ![(0x1abcbfb, 0x93c20), (0x1abcbfb, 0x3094a), (0x1abcbfb, 0x23489), (0x1abcbfb, 0x3104a), (0x1abcbfb, 0x48239), (0x1abcbfb, 0x43021), (0x1abcbfb, 0x43210), (0x35bbbfb, 0x23948)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a152 : Node false ends5 0x17bc1c := by
  apply step 0 1 3 ![(0x1abcbfb, 0x40231), (0x1abcbfb, 0xa903c), (0x1abcbfb, 0x148ba), (0x1abcbfb, 0x214b8), (0x12fc1aa, 0x42301), (0x1abcbfb, 0x4301a), (0x35bbbfb, 0x14328), (0x1abcbfb, 0x341a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a151
    · exact n5a150
    · exact n5a146
    · exact n5a150

set_option maxHeartbeats 2000000 in
theorem n5a153 : Node false ends5 0x13fd51d := by
  apply step 0 1 2 ![(0x17bc1c, 0x349a0), (0x12cd5fc, 0x39a4), (0x12fc1aa, 0x41328), (0x1abcbfb, 0x10b4a), (0x1abcbfb, 0x92c38), (0x35bbbfb, 0x4329), (0x35bbbfb, 0x24138), (0x35bbbfb, 0x23401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a152
    · exact n5a102
    · exact n5a151
    · exact n5a150
    · exact n5a150
    · exact n5a146
    · exact n5a146
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a154 : Node false ends5 0x11bc5aa := by
  apply step 0 1 2 ![(0x13fd51d, 0x39428), (0x35bbbfb, 0x43201), (0x13fd51d, 0x41238), (0x13fd51d, 0x148b2), (0x35bbbfb, 0x32940), (0x1abcbfb, 0x349a), (0x35bbbfb, 0x42310), (0x1abcbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a153
    · exact n5a146
    · exact n5a153
    · exact n5a153
    · exact n5a146
    · exact n5a150
    · exact n5a146
    · exact n5a150

set_option maxHeartbeats 2000000 in
theorem n5a155 : Node false ends5 0x12fdd1d := by
  apply step 0 1 2 ![(0x13fd51d, 0x34092), (0x35bbbfb, 0x43201), (0x11bc5aa, 0x41238), (0x13fd51d, 0x43120), (0x1abcbfb, 0x92c38), (0x35bbbfb, 0x4329), (0x12c5dfc, 0x24183), (0x35bbbfb, 0x23401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a153
    · exact n5a146
    · exact n5a154
    · exact n5a153
    · exact n5a150
    · exact n5a146
    · exact n5a113
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a156 : Node false ends5 0x1a8ddf8 := by
  apply step 1 2 4 ![(0x35bbbfb, 0xab98c), (0x12fdd1d, 0x3a94), (0x12fdd1d, 0xb89a4), (0x12fdd1d, 0x30429), (0x35bbbfb, 0xa8b49), (0x1abcbfb, 0xa4b01), (0x1abcbfb, 0x940b2), (0x35bbbfb, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a155
    · exact n5a155
    · exact n5a155
    · exact n5a146
    · exact n5a150
    · exact n5a150
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a157 : Node false ends5 0x183dcd0 := by
  apply step 0 2 3 ![(0x35bbbfb, 0xacb98), (0x1a8ddf8, 0x4183a), (0x13fd51d, 0xc9ab0), (0x1a8ddf8, 0x4231), (0x1a8ddf8, 0xacb89), (0x35bbbfb, 0xc9a3), (0x12fdd1d, 0x9c03a), (0x35bbbfb, 0x30294)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a156
    · exact n5a153
    · exact n5a156
    · exact n5a156
    · exact n5a146
    · exact n5a155
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a158 : Node false ends5 0x1acddac := by
  apply step 0 1 4 ![(0x12fdd1d, 0x829b4), (0x1a8ddf8, 0x90ac3), (0x183dcd0, 0x821b4), (0x12fdd1d, 0x30429), (0x1abcbfb, 0x4938a), (0x35bbbfb, 0x40392), (0x12fdd1d, 0x8b429), (0x1a8ddf8, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a155
    · exact n5a156
    · exact n5a157
    · exact n5a155
    · exact n5a150
    · exact n5a146
    · exact n5a155
    · exact n5a156

set_option maxHeartbeats 2000000 in
theorem n5a159 : Node false ends5 0x1acddfc := by
  apply step 0 2 3 ![(0x1a8ddf8, 0x43210), (0x35bbbfb, 0xa094b), (0x1acddac, 0x43210), (0x1abcbfb, 0x4293), (0x1abcbfb, 0x39a40), (0x13fd51d, 0x39a4), (0x1abcbfb, 0x34201), (0x12fdd1d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a156
    · exact n5a146
    · exact n5a158
    · exact n5a150
    · exact n5a150
    · exact n5a153
    · exact n5a150
    · exact n5a155

set_option maxHeartbeats 2000000 in
theorem n5a160 : Node false ends5 0x12fc5e5 := by
  apply step 0 1 4 ![(0x35bbbfb, 0x32490), (0x1abcbfb, 0x3094a), (0x1acddfc, 0x32498), (0x1abcbfb, 0x32409), (0x1abcbfb, 0x39402), (0x1abcbfb, 0x43021), (0x35bbbfb, 0x32940), (0x35bbbfb, 0x23948)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a150
    · exact n5a159
    · exact n5a150
    · exact n5a150
    · exact n5a150
    · exact n5a146
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a161 : Node false ends5 0x13fc5f5 := by
  apply step 0 1 2 ![(0x7b3c7, 0x394a0), (0x12dd1fd, 0x3a94), (0x1abcbfb, 0x30a49), (0x35bbbfb, 0x413a), (0x12fc5e5, 0x43210), (0x1abcbfb, 0x3094a), (0x35bbbfb, 0x24138), (0x35bbbfb, 0x3a1c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a95
    · exact n5a81
    · exact n5a150
    · exact n5a146
    · exact n5a160
    · exact n5a150
    · exact n5a146
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a162 : Node false ends5 0x11bc5bb := by
  apply step 0 1 2 ![(0x13fc5f5, 0x34298), (0x13fc5f5, 0x39a4), (0x35bbbfb, 0x13a48), (0x35bbbfb, 0x413a), (0x13fc5f5, 0x24893), (0xfde820e8, 0xc1b8a), (0x35bbbfb, 0x42310), (0x1abcbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a161
    · exact n5a161
    · exact n5a146
    · exact n5a146
    · exact n5a161
    · exact n5a48
    · exact n5a146
    · exact n5a150

set_option maxHeartbeats 2000000 in
theorem n5a163 : Node false ends5 0x11bcbfb := by
  apply step 0 2 3 ![(0x35bbbfb, 0x41382), (0x13fc5f5, 0x14a83), (0x1abcbfb, 0x43210), (0x11bc5bb, 0x42310), (0x35bbbfb, 0x8413a), (0x35bbbfb, 0x13a48), (0x35bbbfb, 0x43210), (0x11b4bfb, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a161
    · exact n5a150
    · exact n5a162
    · exact n5a146
    · exact n5a146
    · exact n5a146
    · exact n5a138

set_option maxHeartbeats 2000000 in
theorem n5a164 : Node false ends5 0x1fbb3b := by
  apply step 0 2 3 ![(0x13fc5f5, 0x18b24), (0x11bcbfb, 0x41302), (0x11bcbfb, 0x2184b), (0x13fc5f5, 0x42031), (0x35bbbfb, 0x41230), (0x13fc5f5, 0x43021), (0x1abcbfb, 0x2184b), (0x11bcbfb, 0x23410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a161
    · exact n5a163
    · exact n5a163
    · exact n5a161
    · exact n5a146
    · exact n5a161
    · exact n5a150
    · exact n5a163

set_option maxHeartbeats 2000000 in
theorem n5a165 : Node false ends5 0x1adddfd := by
  apply step 1 2 3 ![(0x1acddfc, 0x43210), (0x35bbbfb, 0xa410b), (0x1fbb3b, 0x9024b), (0x35bbbfb, 0x43201), (0x35bbbfb, 0x43298), (0x13fc5f5, 0x3a94), (0x1abcbfb, 0x34201), (0x11bcbfb, 0x34201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a159
    · exact n5a146
    · exact n5a164
    · exact n5a146
    · exact n5a146
    · exact n5a161
    · exact n5a150
    · exact n5a163

theorem n5a167 : Node false ends5 0xcac8fb50 := by
  exact last_node (by decide +kernel)

theorem n5a166 : Node false ends5 0xfbd08ac8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a168 : Node false ends5 0x18fb3af := by
  apply step 0 1 4 ![(0x1adddfd, 0x829b4), (0xcac8fb50, 0x9bc8a), (0xfbd08ac8, 0xbc9a), (0x1adddfd, 0x130a4), (0x1adddfd, 0x84293), (0xcac8fb50, 0x8cba9), (0x35bbbfb, 0x1438a), (0x1adddfd, 0x14302)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a165
    · exact n5a167
    · exact n5a166
    · exact n5a165
    · exact n5a165
    · exact n5a167
    · exact n5a146
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a169 : Node false ends5 0x18bd5df := by
  apply step 1 2 3 ![(0x18fb3af, 0x3049a), (0x18fb3af, 0x413a8), (0x18fb3af, 0x42398), (0x1adddfd, 0x24183), (0x35bbbfb, 0x3904a), (0x35bbbfb, 0x31a40), (0x35bbbfb, 0x32940), (0x35bbbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a168
    · exact n5a168
    · exact n5a168
    · exact n5a165
    · exact n5a146
    · exact n5a146
    · exact n5a146
    · exact n5a146

theorem n5a170 : Node false ends5 0xfdc8e0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a171 : Node false ends5 0x12f7737 := by
  apply step 0 2 3 ![(0x18bd5df, 0x120b4), (0x1adddfd, 0x1ac3), (0x18bd5df, 0x214b0), (0xfde8c0a8, 0xab98c), (0x18fb3af, 0x24138), (0x18fb3af, 0x1204b), (0x35bbbfb, 0x23418), (0xfdc8e0a8, 0x8c9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a169
    · exact n5a165
    · exact n5a169
    · exact n5a10
    · exact n5a168
    · exact n5a168
    · exact n5a146
    · exact n5a170

set_option maxHeartbeats 2000000 in
theorem n5a172 : Node false ends5 0x17af3f := by
  apply step 0 1 3 ![(0x12f7737, 0x43128), (0x18bd5df, 0x401ab), (0x1adddfd, 0x42301), (0x18bd5df, 0x14203), (0x18fb3af, 0x41320), (0x1adddfd, 0x340a1), (0x12f7737, 0x38421), (0x12f7737, 0x40321)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a171
    · exact n5a169
    · exact n5a165
    · exact n5a169
    · exact n5a168
    · exact n5a165
    · exact n5a171
    · exact n5a171

set_option maxHeartbeats 2000000 in
theorem n5a173 : Node false ends5 0x18fb3bf := by
  apply step 0 2 3 ![(0x12f7737, 0x18342), (0x18bd5df, 0x43021), (0x18fb3af, 0x43210), (0x1adddfd, 0x24093), (0x35bbbfb, 0x3814a), (0x18bd5df, 0x34102), (0x12f7737, 0x28431), (0x17af3f, 0x31240)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a171
    · exact n5a169
    · exact n5a168
    · exact n5a165
    · exact n5a146
    · exact n5a169
    · exact n5a171
    · exact n5a172

set_option maxHeartbeats 2000000 in
theorem n5a174 : Node false ends5 0x187b1f7 := by
  apply step 0 1 4 ![(0x1adddfd, 0x38c12), (0x18fb3bf, 0x394a), (0x18fb3bf, 0x1384a), (0x1adddfd, 0x130c2), (0x1adddfd, 0x43821), (0x18fb3bf, 0x43012), (0x35bbbfb, 0x31a40), (0xfde820e8, 0xc2b98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a165
    · exact n5a173
    · exact n5a173
    · exact n5a165
    · exact n5a165
    · exact n5a173
    · exact n5a146
    · exact n5a48

theorem n5a175 : Node false ends5 0xd810fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a176 : Node false ends5 0x13f8eae := by
  apply step 0 1 3 ![(0x1adddfd, 0x82bc1), (0x187b1f7, 0x32489), (0x187b1f7, 0x82c31), (0x1adddfd, 0x218b4), (0x18fb3bf, 0x38429), (0x18fb3bf, 0x32984), (0xd810fbd8, 0x3a094), (0x1adddfd, 0x32148)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a165
    · exact n5a174
    · exact n5a174
    · exact n5a165
    · exact n5a173
    · exact n5a173
    · exact n5a175
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a177 : Node false ends5 0x187b3f7 := by
  apply step 0 2 3 ![(0x13f8eae, 0xa18bc), (0x18fb3bf, 0x403a9), (0x18fb3bf, 0x43210), (0x13f8eae, 0x240b9), (0x1adddfd, 0x4389a), (0x187b1f7, 0x43210), (0x13f8eae, 0x24389), (0x1adddfd, 0x130c2)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a176
    · exact n5a173
    · exact n5a173
    · exact n5a176
    · exact n5a165
    · exact n5a174
    · exact n5a176
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a178 : Node false ends5 0x18fb3ff := by
  apply step 0 1 2 ![(0x18fb3bf, 0x34a90), (0x35bbbfb, 0x30a41), (0x1adddfd, 0x43201), (0x187b3f7, 0x43210), (0x1adddfd, 0x34102), (0x187b3f7, 0x34120), (0x18fb3bf, 0x43210), (0x35bbbfb, 0x40239)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a173
    · exact n5a146
    · exact n5a165
    · exact n5a177
    · exact n5a165
    · exact n5a177
    · exact n5a173
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a179 : Node false ends5 0x1acf5ec := by
  apply step 0 1 4 ![(0x1adddfd, 0x9acb0), (0x1adddfd, 0x90ac3), (0x18fb3ff, 0x8123c), (0x1adddfd, 0xa09c3), (0x18fb3ff, 0x493a8), (0x18fb3ff, 0x492b0), (0x1a8ddf8, 0x43120), (0x1adddfd, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a165
    · exact n5a165
    · exact n5a178
    · exact n5a165
    · exact n5a178
    · exact n5a178
    · exact n5a156
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a180 : Node false ends5 0x12fdd8d := by
  apply step 1 2 3 ![(0x1acf5ec, 0x42318), (0x18fb3ff, 0x412b0), (0x18fb3ff, 0x24938), (0x1adddfd, 0x24183), (0x1adddfd, 0x24813), (0x1adddfd, 0x39a4), (0x35bbbfb, 0x23498), (0x1adddfd, 0x23410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a179
    · exact n5a178
    · exact n5a178
    · exact n5a165
    · exact n5a165
    · exact n5a165
    · exact n5a146
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a181 : Node false ends5 0x18bd8fa := by
  apply step 1 2 3 ![(0x1acf5ec, 0x43120), (0x1adddfd, 0xa18b4), (0x18fb3ff, 0x42398), (0x12fdd8d, 0x41328), (0x18fb3ff, 0x3a489), (0x1acf5ec, 0x3a0c1), (0x1adddfd, 0x34201), (0x1adddfd, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a179
    · exact n5a165
    · exact n5a178
    · exact n5a180
    · exact n5a178
    · exact n5a179
    · exact n5a165
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a182 : Node false ends5 0x1acf5fc := by
  apply step 0 1 3 ![(0x1acf5ec, 0x43210), (0x35bbbfb, 0x40392), (0x12fdd8d, 0x8b41a), (0x18fb3ff, 0x1a4b), (0x18fb3ff, 0x93a48), (0x13fd51d, 0x39a4), (0x18bd8fa, 0x34102), (0x12fdd8d, 0x3041a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a179
    · exact n5a146
    · exact n5a180
    · exact n5a178
    · exact n5a178
    · exact n5a153
    · exact n5a181
    · exact n5a180

set_option maxHeartbeats 2000000 in
theorem n5a183 : Node false ends5 0x183ddd0 := by
  apply step 0 2 3 ![(0x77780248, 0xc2390), (0x1acf5fc, 0x42839), (0x1acf5fc, 0x42398), (0x1acf5fc, 0x4231), (0x1acf5fc, 0x34021), (0x18fb3ff, 0xa31c), (0x18fb3ff, 0x34210), (0x1acf5fc, 0x3924)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a57
    · exact n5a182
    · exact n5a182
    · exact n5a182
    · exact n5a182
    · exact n5a178
    · exact n5a178
    · exact n5a182

set_option maxHeartbeats 2000000 in
theorem n5a184 : Node false ends5 0x1acfdac := by
  apply step 0 1 4 ![(0x1acf5fc, 0x98cb2), (0x1acf5fc, 0x90ca3), (0x183ddd0, 0x821b4), (0x1acf5fc, 0x43210), (0x18fb3ff, 0x493a8), (0x18fb3ff, 0x492b0), (0x1acf5fc, 0x4812b), (0x1acf5fc, 0x42318)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a182
    · exact n5a182
    · exact n5a183
    · exact n5a182
    · exact n5a178
    · exact n5a178
    · exact n5a182
    · exact n5a182

theorem n5a185 : Node false ends5 0xe8e801e8 := by
  exact last_node (by decide +kernel)

theorem n5a187 : Node false ends5 0xe2c0fea8 := by
  exact last_node (by decide +kernel)

theorem n5a186 : Node false ends5 0x77786008 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a188 : Node false ends5 0x1a8a9fc := by
  apply step 1 2 4 ![(0xe8e801e8, 0x1a0bc), (0x1acf5fc, 0xabc98), (0x1acf5fc, 0x9bca8), (0xe2c0fea8, 0x4ab09), (0x18fb3ff, 0x4a398), (0x1adddfd, 0x34120), (0x1adddfd, 0x34210), (0x77786008, 0xc0b9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a185
    · exact n5a182
    · exact n5a182
    · exact n5a187
    · exact n5a178
    · exact n5a165
    · exact n5a165
    · exact n5a186

theorem n5a189 : Node false ends5 0x7f486028 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a190 : Node false ends5 0x12c7770 := by
  apply step 0 2 3 ![(0x1acfdac, 0xba89c), (0x1acf5fc, 0x41230), (0x1acf5fc, 0x42318), (0x1a8a9fc, 0x4239), (0x1acfdac, 0x34892), (0x1acf5fc, 0x43210), (0x35bbbfb, 0x1302c), (0x7f486028, 0x8c9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a184
    · exact n5a182
    · exact n5a182
    · exact n5a188
    · exact n5a184
    · exact n5a182
    · exact n5a146
    · exact n5a189

set_option maxHeartbeats 2000000 in
theorem n5a191 : Node false ends5 0x1a9acfc := by
  apply step 0 1 3 ![(0x1acf5fc, 0x4812b), (0x1adddfd, 0x34210), (0x12c7770, 0x82143), (0x1acf5fc, 0x34210), (0x18fb3ff, 0x394a8), (0x1adddfd, 0x43210), (0x1a8a9fc, 0x34210), (0x1adddfd, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a182
    · exact n5a165
    · exact n5a190
    · exact n5a182
    · exact n5a178
    · exact n5a165
    · exact n5a188
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a192 : Node false ends5 0x1acadfc := by
  apply step 0 1 3 ![(0x35bbbfb, 0x42381), (0x1adddfd, 0x940b2), (0x1acfdac, 0x43120), (0x1adddfd, 0x41230), (0x18fb3ff, 0x94a38), (0x1adddfd, 0x43210), (0x1a9acfc, 0x34210), (0x1acf5fc, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a146
    · exact n5a165
    · exact n5a184
    · exact n5a165
    · exact n5a178
    · exact n5a165
    · exact n5a191
    · exact n5a182

set_option maxHeartbeats 2000000 in
theorem n5a193 : Node false ends5 0x1acfdfc := by
  apply step 0 2 3 ![(0x1acf5fc, 0x4821b), (0x35bbbfb, 0xa094b), (0x1acfdac, 0x43210), (0x18fb3ff, 0x40293), (0x18fb3ff, 0x493a8), (0x1acf5fc, 0x43210), (0x1acadfc, 0x43210), (0x12fdd1d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a182
    · exact n5a146
    · exact n5a184
    · exact n5a178
    · exact n5a178
    · exact n5a182
    · exact n5a192
    · exact n5a155

set_option maxHeartbeats 2000000 in
theorem n5a194 : Node false ends5 0x1a9fca8 := by
  apply step 1 2 3 ![(0x1acfdfc, 0x4821b), (0x1adddfd, 0xa09b4), (0x1adddfd, 0x90ab4), (0x7f684068, 0xc3a90), (0x1acfdfc, 0x84213), (0x1adddfd, 0xac938), (0x1adddfd, 0x9ca38), (0x7f684068, 0xba9c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a193
    · exact n5a165
    · exact n5a165
    · exact n5a44
    · exact n5a193
    · exact n5a165
    · exact n5a165
    · exact n5a44

set_option maxHeartbeats 2000000 in
theorem n5a195 : Node false ends5 0x1adfcac := by
  apply step 0 1 3 ![(0x1acfdfc, 0x43210), (0x1adddfd, 0x9bc02), (0x1a9fca8, 0x43210), (0x1adddfd, 0x41032), (0x18fb3ff, 0x3948a), (0x1adddfd, 0x43210), (0x1acfdfc, 0x34120), (0x1adddfd, 0x3041a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a193
    · exact n5a165
    · exact n5a194
    · exact n5a165
    · exact n5a178
    · exact n5a165
    · exact n5a193
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a196 : Node false ends5 0x13cabac := by
  apply step 0 1 4 ![(0x7f684068, 0xcba9), (0x1adfcac, 0x34210), (0x7f684068, 0xca9b), (0x1adddfd, 0x21cb0), (0x1adfcac, 0x43a01), (0x7f684068, 0xc0ab9), (0x7f486028, 0xc0ba9), (0x7f684068, 0xc0b9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a44
    · exact n5a195
    · exact n5a44
    · exact n5a165
    · exact n5a195
    · exact n5a44
    · exact n5a189
    · exact n5a44

set_option maxHeartbeats 2000000 in
theorem n5a197 : Node false ends5 0x13cafac := by
  apply step 0 1 3 ![(0x1adfcac, 0x82bc1), (0x1adfcac, 0x2831c), (0x1acfdfc, 0x41328), (0x1adfcac, 0x14230), (0x1adfcac, 0x43a01), (0x1adfcac, 0x34210), (0x13cabac, 0x43210), (0x35bbbfb, 0x31420)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a195
    · exact n5a195
    · exact n5a193
    · exact n5a195
    · exact n5a195
    · exact n5a195
    · exact n5a196
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a198 : Node false ends5 0x183ddd1 := by
  apply step 0 2 3 ![(0x1adfcac, 0xab18c), (0x1adfcac, 0x9ac3), (0x1adfcac, 0x24938), (0x1adfcac, 0x42183), (0x13cafac, 0x43928), (0x18fb3ff, 0x413a8), (0x18fb3ff, 0x34210), (0x13cafac, 0x923c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a195
    · exact n5a195
    · exact n5a195
    · exact n5a195
    · exact n5a197
    · exact n5a178
    · exact n5a178
    · exact n5a197

set_option maxHeartbeats 2000000 in
theorem n5a199 : Node false ends5 0x1afbcac := by
  apply step 1 2 3 ![(0x1adfcac, 0x43210), (0x13cafac, 0x8142b), (0x1adfcac, 0x2841b), (0x35bbbfb, 0x2184b), (0x1adfcac, 0x34a01), (0x183ddd1, 0x314a8), (0x1adfcac, 0x82cb1), (0x13cafac, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a195
    · exact n5a197
    · exact n5a195
    · exact n5a146
    · exact n5a195
    · exact n5a198
    · exact n5a195
    · exact n5a197

set_option maxHeartbeats 2000000 in
theorem n5a200 : Node false ends5 0x18bf5c5 := by
  apply step 0 1 3 ![(0x183ddd0, 0x42839), (0x1adfcac, 0xa9c3), (0x35bbbfb, 0x28b49), (0x1afbcac, 0x14a38), (0x1afbcac, 0x43281), (0x18fb3ff, 0x42398), (0x18fb3ff, 0x34120), (0x1acfdfc, 0x3a14)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a183
    · exact n5a195
    · exact n5a146
    · exact n5a199
    · exact n5a199
    · exact n5a178
    · exact n5a178
    · exact n5a193

set_option maxHeartbeats 2000000 in
theorem n5a201 : Node false ends5 0x359e248 := by
  apply step 1 2 4 ![(0x1adfcac, 0xc9a8b), (0x18bf5c5, 0xcba90), (0x18bf5c5, 0x92c03), (0x18bf5c5, 0x83c12), (0x18bf5c5, 0x384a9), (0x18bf5c5, 0x4103a), (0x18bf5c5, 0x294b8), (0x1adfcac, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a195
    · exact n5a200
    · exact n5a200
    · exact n5a200
    · exact n5a200
    · exact n5a200
    · exact n5a200
    · exact n5a195

set_option maxHeartbeats 2000000 in
theorem n5a202 : Node false ends5 0x359f258 := by
  apply step 0 1 4 ![(0x359e248, 0x43210), (0x1adfcac, 0x90cb2), (0x1acfdfc, 0x138a4), (0x1adfcac, 0x1a38c), (0x1afbcac, 0x8a31c), (0x1adfcac, 0x43021), (0x1adfcac, 0x14832), (0x18bf5c5, 0x4103a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a201
    · exact n5a195
    · exact n5a193
    · exact n5a195
    · exact n5a199
    · exact n5a195
    · exact n5a195
    · exact n5a200

set_option maxHeartbeats 2000000 in
theorem n5a203 : Node false ends5 0x359f3c8 := by
  apply step 0 2 3 ![(0x1adfcac, 0xb9ac0), (0x18bf5c5, 0x4012b), (0x18bf5c5, 0x184ab), (0x359f258, 0x42301), (0x1afbcac, 0x8a31c), (0x1adfcac, 0x4923), (0x35bbbfb, 0x1384a), (0x35bbbfb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a195
    · exact n5a200
    · exact n5a200
    · exact n5a202
    · exact n5a199
    · exact n5a195
    · exact n5a146
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a204 : Node false ends5 0x35ad9d8 := by
  apply step 0 3 4 ![(0x359f3c8, 0x9c0b2), (0x359f3c8, 0xab8c1), (0x1adfcac, 0xa8cb1), (0x18bf5c5, 0x3104a), (0x18bf5c5, 0x42839), (0x1adfcac, 0x90bc2), (0x1afbcac, 0x43812), (0x1afbcac, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a203
    · exact n5a203
    · exact n5a195
    · exact n5a200
    · exact n5a200
    · exact n5a195
    · exact n5a199
    · exact n5a199

set_option maxHeartbeats 2000000 in
theorem n5a205 : Node false ends5 0x3d9fad8 := by
  apply step 0 2 3 ![(0x1adfcac, 0xa8bc1), (0x18bf5c5, 0xa1b84), (0x35ad9d8, 0x8ac1b), (0x359f3c8, 0x42301), (0x1afbcac, 0x34812), (0x1adfcac, 0x43021), (0x35bbbfb, 0x31482), (0x35ad9d8, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a195
    · exact n5a200
    · exact n5a204
    · exact n5a203
    · exact n5a199
    · exact n5a195
    · exact n5a146
    · exact n5a204

set_option maxHeartbeats 2000000 in
theorem n5a206 : Node false ends5 0x183ddd3 := by
  apply step 0 2 3 ![(0x77780248, 0xc2390), (0x3d9fad8, 0x9c3a), (0x1acfdfc, 0x42398), (0x18fb3ff, 0x42103), (0x1adddfd, 0x34812), (0x18fb3ff, 0x413a8), (0x18fb3ff, 0x34210), (0x1adddfd, 0x14a83)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a57
    · exact n5a205
    · exact n5a193
    · exact n5a178
    · exact n5a165
    · exact n5a178
    · exact n5a178
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a207 : Node false ends5 0x18bf5cf := by
  apply step 0 1 2 ![(0x183ddd3, 0x42839), (0x1adddfd, 0x43120), (0x35bbbfb, 0x31a40), (0x183ddd3, 0x43120), (0x1adddfd, 0x34012), (0x18fb3ff, 0x42398), (0x18fb3ff, 0x24839), (0x1adddfd, 0x24983)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a206
    · exact n5a165
    · exact n5a146
    · exact n5a206
    · exact n5a165
    · exact n5a178
    · exact n5a178
    · exact n5a165

set_option maxHeartbeats 2000000 in
theorem n5a208 : Node false ends5 0x3dddfdd := by
  apply step 0 2 4 ![(0x3d9fad8, 0x34128), (0x1acfdfc, 0x9cb2), (0x18bf5cf, 0x293c0), (0x1adddfd, 0x29c3), (0x1acfdfc, 0x43812), (0x18fb3ff, 0x4039a), (0x1adddfd, 0x42389), (0x35bbbfb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a205
    · exact n5a193
    · exact n5a207
    · exact n5a165
    · exact n5a193
    · exact n5a178
    · exact n5a165
    · exact n5a146

set_option maxHeartbeats 2000000 in
theorem n5a209 : Node false ends5 0x11f7377 := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x3dddfdd, 0xa1b4), (0x3dddfdd, 0x24390), (0x3dddfdd, 0x134a0), (0x3dddfdd, 0x34290), (0xfde8c0a8, 0xba98c), (0xe2c0fea8, 0xb9ca), (0xac20fee8, 0x1bca8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a208
    · exact n5a208
    · exact n5a208
    · exact n5a208
    · exact n5a10
    · exact n5a187
    · exact n5a34

theorem n5a210 : Node false ends5 0xfde8a0c8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a211 : Node false ends5 0x17abbf := by
  apply step 1 2 3 ![(0x3dddfdd, 0x83429), (0x11f7377, 0x81342), (0x11f7377, 0x82341), (0x11f7377, 0x34821), (0x3dddfdd, 0x382c1), (0xfde8a0c8, 0xc09ba), (0xfde8a0c8, 0xc0ab9), (0xd840fee8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a209
    · exact n5a209
    · exact n5a209
    · exact n5a208
    · exact n5a210
    · exact n5a210
    · exact n5a15

set_option maxHeartbeats 2000000 in
theorem n5a212 : Node false ends5 0x172fbf := by
  apply step 0 1 3 ![(0x11f7377, 0x43928), (0x3dddfdd, 0x403a1), (0xfde8a0c8, 0x9bca0), (0x11f7377, 0x43021), (0x3dddfdd, 0x41203), (0x11f7377, 0x40132), (0x17abbf, 0x43210), (0xfde8a0c8, 0xa8bc9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a209
    · exact n5a208
    · exact n5a210
    · exact n5a209
    · exact n5a208
    · exact n5a209
    · exact n5a211
    · exact n5a210

set_option maxHeartbeats 2000000 in
theorem n5a213 : Node false ends5 0x12f773f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x1240b), (0x3dddfdd, 0x4218b), (0x3dddfdd, 0x13402), (0x17abbf, 0x2410b), (0x3dddfdd, 0x124b8), (0x12f753f, 0x43210), (0x172fbf, 0x21348), (0x11f7377, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a208
    · exact n5a208
    · exact n5a211
    · exact n5a208
    · exact n5a71
    · exact n5a212
    · exact n5a209

set_option maxHeartbeats 2000000 in
theorem n5a214 : Node false ends5 0x1faebf := by
  apply step 0 1 4 ![(0x12f773f, 0x34821), (0x12f773f, 0x39420), (0x12f773f, 0x38421), (0x12f773f, 0x24103), (0x12f773f, 0x83249), (0x3dddfdd, 0x28314), (0x12f773f, 0x41382), (0x3dddfdd, 0x41203)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a213
    · exact n5a213
    · exact n5a213
    · exact n5a213
    · exact n5a213
    · exact n5a208
    · exact n5a213
    · exact n5a208

set_option maxHeartbeats 2000000 in
theorem n5a215 : Node false ends5 0x18fbbbf := by
  apply step 0 2 3 ![(0x3dddfdd, 0x813c2), (0x183ddd3, 0x43201), (0x18fb3bf, 0x42389), (0x1faebf, 0x2418b), (0x1faebf, 0x3481a), (0x18bd5df, 0x34102), (0x12f773f, 0x28431), (0x12f773f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a206
    · exact n5a173
    · exact n5a214
    · exact n5a214
    · exact n5a169
    · exact n5a213
    · exact n5a213

set_option maxHeartbeats 2000000 in
theorem n5a216 : Node false ends5 0x11babbf := by
  apply step 1 2 3 ![(0x7f684068, 0xc0ba9), (0x18fbbbf, 0x1483a), (0x18fbbbf, 0x24839), (0xfde8a0c8, 0xc0a9b), (0x18fbbbf, 0x34829), (0xfde8a0c8, 0xc0b9a), (0x18fbbbf, 0x34210), (0xd840fee8, 0x4b9a0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a44
    · exact n5a215
    · exact n5a215
    · exact n5a210
    · exact n5a215
    · exact n5a210
    · exact n5a215
    · exact n5a15

theorem n5a217 : Node false ends5 0x5e48eca0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a218 : Node false ends5 0x11b577f := by
  apply step 1 2 3 ![(0x5e48eca0, 0x9cb8a), (0x18fbbbf, 0x1403a), (0x11babbf, 0x42138), (0x18fbbbf, 0x14238), (0x11babbf, 0x43128), (0x18fbbbf, 0x14328), (0xe2c0fea8, 0x1bc8a), (0xfee8e088, 0xc89ba)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a217
    · exact n5a215
    · exact n5a216
    · exact n5a215
    · exact n5a216
    · exact n5a215
    · exact n5a187
    · exact n5a31

set_option maxHeartbeats 2000000 in
theorem n5a219 : Node false ends5 0x1b2fbf := by
  apply step 0 1 3 ![(0x11b577f, 0x48132), (0x5e48eca0, 0xcba9), (0x11b577f, 0x14283), (0x18fbbbf, 0x1428b), (0x11b577f, 0x34281), (0x18fbbbf, 0x34289), (0x11b577f, 0x43128), (0xe840fde8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a218
    · exact n5a217
    · exact n5a218
    · exact n5a215
    · exact n5a218
    · exact n5a215
    · exact n5a218
    · exact n5a55

set_option maxHeartbeats 2000000 in
theorem n5a220 : Node false ends5 0x11f737f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x18fbbbf, 0xa41b), (0x18fbbbf, 0x24138), (0x3dddfdd, 0x134a0), (0x18fbbbf, 0x34128), (0x11babbf, 0x3104a), (0x1b2fbf, 0x31248), (0x11b577f, 0x34012)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a215
    · exact n5a215
    · exact n5a208
    · exact n5a215
    · exact n5a216
    · exact n5a219
    · exact n5a218

theorem n5a221 : Node false ends5 0xfde8e440 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a222 : Node false ends5 0x11b2bff := by
  apply step 0 1 2 ![(0x11f737f, 0x38241), (0x3dddfdd, 0x32410), (0x3dddfdd, 0x42301), (0x11f737f, 0x40213), (0x11f737f, 0x32148), (0x18fbbbf, 0x24310), (0x11f737f, 0x14832), (0xfde8e440, 0x9cba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a220
    · exact n5a208
    · exact n5a208
    · exact n5a220
    · exact n5a220
    · exact n5a215
    · exact n5a220
    · exact n5a221

set_option maxHeartbeats 2000000 in
theorem n5a223 : Node false ends5 0x12f777f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x1240b), (0x3dddfdd, 0x4218b), (0x18fbbbf, 0x24138), (0x11f737f, 0x42301), (0x18fbbbf, 0x42318), (0x12f757f, 0x43210), (0x11b2bff, 0x23418), (0x11f737f, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a208
    · exact n5a215
    · exact n5a220
    · exact n5a215
    · exact n5a79
    · exact n5a222
    · exact n5a220

set_option maxHeartbeats 2000000 in
theorem n5a224 : Node false ends5 0x12f5f3f := by
  apply step 0 1 3 ![(0x3dddfdd, 0x41238), (0x12f777f, 0x24b09), (0x12f777f, 0x43120), (0x12f777f, 0x14203), (0x3dddfdd, 0x214b8), (0x12f777f, 0x34021), (0x12f777f, 0x31428), (0x11f7377, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a223
    · exact n5a223
    · exact n5a223
    · exact n5a208
    · exact n5a223
    · exact n5a223
    · exact n5a209

set_option maxHeartbeats 2000000 in
theorem n5a225 : Node false ends5 0x13c5f5c := by
  apply step 0 1 3 ![(0x3dddfdd, 0xb9ca0), (0x3dddfdd, 0x4201b), (0x12f777f, 0x43120), (0x12f5f3f, 0x43012), (0x12f5f3f, 0x34201), (0x12f777f, 0x34021), (0x12f777f, 0x21034), (0x12f777f, 0x3214)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a208
    · exact n5a223
    · exact n5a224
    · exact n5a224
    · exact n5a223
    · exact n5a223
    · exact n5a223

set_option maxHeartbeats 2000000 in
theorem n5a226 : Node false ends5 0x1acbbbc := by
  apply step 0 2 3 ![(0x3dddfdd, 0x4183a), (0x3dddfdd, 0x1348a), (0x3dddfdd, 0x42839), (0x12f777f, 0x4920b), (0x12f5f3f, 0x4983a), (0x18fbbbf, 0x3148a), (0x13c5f5c, 0x82314), (0x12f777f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a208
    · exact n5a208
    · exact n5a223
    · exact n5a224
    · exact n5a215
    · exact n5a225
    · exact n5a223

set_option maxHeartbeats 2000000 in
theorem n5a227 : Node false ends5 0x1afbbbf := by
  apply step 1 2 3 ![(0x1acbbbc, 0x43210), (0x12f5f3f, 0x18432), (0x18bd5df, 0x24893), (0x12f777f, 0x42318), (0x3dddfdd, 0x82413), (0x18fbbbf, 0x34120), (0x12f5f3f, 0x28341), (0x12f777f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a226
    · exact n5a224
    · exact n5a169
    · exact n5a223
    · exact n5a208
    · exact n5a215
    · exact n5a224
    · exact n5a223

set_option maxHeartbeats 2000000 in
theorem n5a228 : Node false ends5 0x11bcddf := by
  apply step 0 2 3 ![(0x7f684068, 0xc1ba8), (0x1afbbbf, 0x493a), (0x1afbbbf, 0x2490b), (0xfde820e8, 0xc1a8b), (0x1afbbbf, 0x3490a), (0xfde820e8, 0xc1b8a), (0xd810fbd8, 0x3ac89), (0x3dddfdd, 0x30294)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a44
    · exact n5a227
    · exact n5a227
    · exact n5a48
    · exact n5a227
    · exact n5a48
    · exact n5a175
    · exact n5a208

set_option maxHeartbeats 2000000 in
theorem n5a229 : Node false ends5 0x19bcddf := by
  apply step 0 2 4 ![(0x3dddfdd, 0xa81c3), (0x3dddfdd, 0x92c3), (0x1afbbbf, 0x2831c), (0x11b4bfb, 0x32049), (0x3dddfdd, 0x483a9), (0x1afbbbf, 0x493a), (0x1afbbbf, 0x24938), (0x11bcddf, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a208
    · exact n5a227
    · exact n5a138
    · exact n5a208
    · exact n5a227
    · exact n5a227
    · exact n5a228

set_option maxHeartbeats 2000000 in
theorem n5a230 : Node false ends5 0x19bcfdf := by
  apply step 0 1 3 ![(0x19bcddf, 0x4821b), (0x1afbbbf, 0x34201), (0x3dddfdd, 0x23498), (0x19bcddf, 0x2049b), (0x3dddfdd, 0x29304), (0x19bcddf, 0x43210), (0x19bcddf, 0x23498), (0x3dddfdd, 0x20394)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a229
    · exact n5a227
    · exact n5a208
    · exact n5a229
    · exact n5a208
    · exact n5a229
    · exact n5a229
    · exact n5a208

theorem n5a231 : Node false ends5 0xfde8c580 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a232 : Node false ends5 0x11fa3bf := by
  apply step 0 1 4 ![(0x19bcfdf, 0x832c1), (0x3dddfdd, 0x304a1), (0x3dddfdd, 0x34201), (0xfde8c580, 0xb98a4), (0x19bcfdf, 0x38412), (0x19bcfdf, 0x43201), (0x1afbbbf, 0x43120), (0xfde8c580, 0x9cab8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a230
    · exact n5a208
    · exact n5a208
    · exact n5a231
    · exact n5a230
    · exact n5a230
    · exact n5a227
    · exact n5a231

set_option maxHeartbeats 2000000 in
theorem n5a233 : Node false ends5 0x11f8bbf := by
  apply step 0 1 4 ![(0x19bcfdf, 0x832c1), (0x3dddfdd, 0x34210), (0x3dddfdd, 0x34201), (0x11fa3bf, 0x1302c), (0x11fa3bf, 0x83241), (0x19bcfdf, 0x43201), (0x1afbbbf, 0x34210), (0x11fa3bf, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a230
    · exact n5a208
    · exact n5a208
    · exact n5a232
    · exact n5a232
    · exact n5a230
    · exact n5a227
    · exact n5a232

theorem n5a234 : Node false ends5 0xfee880e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a235 : Node false ends5 0x11b1bff := by
  apply step 0 1 2 ![(0x11f8bbf, 0x14382), (0x19bcfdf, 0x4392), (0x19bcfdf, 0x14382), (0xfee880e8, 0x9acb8), (0x11f8bbf, 0x24389), (0x3dddfdd, 0x41382), (0xfee880e8, 0x98abc), (0x1afbbbf, 0x41328)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a233
    · exact n5a230
    · exact n5a230
    · exact n5a234
    · exact n5a233
    · exact n5a208
    · exact n5a234
    · exact n5a227

set_option maxHeartbeats 2000000 in
theorem n5a236 : Node false ends5 0x11fabbf := by
  apply step 1 2 3 ![(0x19bcfdf, 0x43201), (0x1afbbbf, 0x1483a), (0x1afbbbf, 0x2481b), (0x11fa3bf, 0x42310), (0x1afbbbf, 0x3481a), (0x11fa3bf, 0x43210), (0x11f8bbf, 0x43210), (0x11b1bff, 0x32148)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a230
    · exact n5a227
    · exact n5a227
    · exact n5a232
    · exact n5a227
    · exact n5a232
    · exact n5a233
    · exact n5a235

set_option maxHeartbeats 2000000 in
theorem n5a237 : Node false ends5 0x11fbbbf := by
  apply step 0 2 3 ![(0x19bcfdf, 0x814b2), (0x19bcfdf, 0x43102), (0x1afbbbf, 0x43210), (0x11fb1bf, 0x42310), (0x1afbbbf, 0x42310), (0x11fb1bf, 0x43210), (0x11fabbf, 0x43210), (0x11b1bff, 0x32410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a230
    · exact n5a230
    · exact n5a227
    · exact n5a64
    · exact n5a227
    · exact n5a64
    · exact n5a236
    · exact n5a235

set_option maxHeartbeats 2000000 in
theorem n5a239 : Node false ends5 0x18bd39b := by
  apply step 0 2 3 ![(0x3dddfdd, 0xb8412), (0x11fbbbf, 0xa104b), (0x3dddfdd, 0x824b1), (0x11fbbbf, 0x24b10), (0x11fbbbf, 0x43812), (0x1afbbbf, 0x42398), (0x11fbbbf, 0x1834a), (0x11fbbbf, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a237
    · exact n5a208
    · exact n5a237
    · exact n5a237
    · exact n5a227
    · exact n5a237
    · exact n5a237

set_option maxHeartbeats 2000000 in
theorem n5a240 : Node false ends5 0x18bd9fb := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x19bcfdf, 0x94a3), (0x18bd39b, 0x42389), (0x11fbbbf, 0x42301), (0x11fbbbf, 0x34a89), (0x3dddfdd, 0x42983), (0x11fbbbf, 0x23489), (0x12db1fd, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a230
    · exact n5a239
    · exact n5a237
    · exact n5a237
    · exact n5a208
    · exact n5a237
    · exact n5a82

set_option maxHeartbeats 2000000 in
theorem n5a238 : Node false ends5 0x1f3fbf := by
  apply step 0 1 3 ![(0x11fbbbf, 0x43829), (0x19bcfdf, 0x43298), (0x19bcfdf, 0x12483), (0x11fbbbf, 0x42013), (0x11fbbbf, 0x34829), (0x19bcfdf, 0x34298), (0x11fbbbf, 0x43210), (0x1afbbbf, 0x21438)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a237
    · exact n5a230
    · exact n5a230
    · exact n5a237
    · exact n5a237
    · exact n5a230
    · exact n5a237
    · exact n5a227

set_option maxHeartbeats 2000000 in
theorem n5a241 : Node false ends5 0x11bb1ff := by
  apply step 0 1 2 ![(0x1f3fbf, 0x34a81), (0x3dddfdd, 0x41320), (0x3dddfdd, 0x42301), (0x11fbbbf, 0x41302), (0x11fbbbf, 0x24839), (0x11fbbbf, 0x43201), (0x11fbbbf, 0x43210), (0x1f3fbf, 0x13428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a238
    · exact n5a208
    · exact n5a208
    · exact n5a237
    · exact n5a237
    · exact n5a237
    · exact n5a237
    · exact n5a238

set_option maxHeartbeats 2000000 in
theorem n5a242 : Node false ends5 0x1afbfbf := by
  apply step 0 1 3 ![(0x19bcfdf, 0x824b1), (0x18bd9fb, 0x42398), (0x3dddfdd, 0x182b4), (0x11bb1ff, 0x41320), (0x1f3fbf, 0x34829), (0x19bcfdf, 0x34201), (0x1afbbbf, 0x43210), (0x11fbbbf, 0x34120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a230
    · exact n5a240
    · exact n5a208
    · exact n5a241
    · exact n5a238
    · exact n5a230
    · exact n5a227
    · exact n5a237

set_option maxHeartbeats 2000000 in
theorem n5a243 : Node false ends5 0x359f3d9 := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x1afbfbf, 0x14a03), (0x1afbfbf, 0x24903), (0x3dddfdd, 0x134a0), (0x1afbfbf, 0x34182), (0x12dcdad, 0x43021), (0x3dddfdd, 0x183a4), (0x1afbfbf, 0x2349)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a242
    · exact n5a242
    · exact n5a208
    · exact n5a242
    · exact n5a52
    · exact n5a208
    · exact n5a242

set_option maxHeartbeats 2000000 in
theorem n5a244 : Node false ends5 0x12fc5ef := by
  apply step 0 1 4 ![(0x3dddfdd, 0x34218), (0x3dddfdd, 0x24310), (0x1afbfbf, 0x28439), (0x1afbfbf, 0x30429), (0x1afbfbf, 0x43821), (0x1afbfbf, 0x42031), (0x3dddfdd, 0x39204), (0x3dddfdd, 0x29384)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a208
    · exact n5a242
    · exact n5a242
    · exact n5a242
    · exact n5a242
    · exact n5a208
    · exact n5a208

set_option maxHeartbeats 2000000 in
theorem n5a245 : Node false ends5 0x35bfb5b := by
  apply step 0 1 3 ![(0x3dddfdd, 0x4290b), (0x359f3d9, 0x42301), (0x12fc5ef, 0x41238), (0x18bf1fb, 0x14a03), (0x1afbfbf, 0x34812), (0x1afbfbf, 0x34021), (0x35abbfa, 0x1384a), (0x1afbfbf, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a243
    · exact n5a244
    · exact n5a63
    · exact n5a242
    · exact n5a242
    · exact n5a134
    · exact n5a242

set_option maxHeartbeats 2000000 in
theorem n5a246 : Node false ends5 0x161efe := by
  apply step 0 1 3 ![(0x1afbfbf, 0x439a0), (0x35bfb5b, 0x40a39), (0x35bfb5b, 0x41a38), (0x35bfb5b, 0x431a0), (0x35bfb5b, 0x32948), (0x35bfb5b, 0x3094a), (0x35bfb5b, 0x3184a), (0x5e48eca0, 0xac9b8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a242
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a217

set_option maxHeartbeats 2000000 in
theorem n5a247 : Node false ends5 0x1e36fe := by
  apply step 0 2 3 ![(0x1afbfbf, 0x43a90), (0x161efe, 0x43102), (0x35bfb5b, 0x42839), (0x35bfb5b, 0x43290), (0x35bfb5b, 0x3184a), (0x35bfb5b, 0x30a49), (0x1afbfbf, 0x349a0), (0x161efe, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a242
    · exact n5a246
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a242
    · exact n5a246

set_option maxHeartbeats 2000000 in
theorem n5a248 : Node false ends5 0x1e3efe := by
  apply step 0 1 3 ![(0x1afbfbf, 0x438a1), (0x35bfb5b, 0x4093a), (0x35bfb5b, 0x1284b), (0x35bfb5b, 0x431a0), (0x1afbfbf, 0x348a1), (0x35bfb5b, 0x3094a), (0x35bfb5b, 0x3184a), (0x1e36fe, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a242
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a242
    · exact n5a245
    · exact n5a245
    · exact n5a247

set_option maxHeartbeats 2000000 in
theorem n5a249 : Node false ends5 0x19b9bdf := by
  apply step 0 2 3 ![(0x3dddfdd, 0x4310a), (0x1afbfbf, 0x43021), (0x1afbfbf, 0x8214b), (0x11b95bf, 0x42310), (0x1e3efe, 0x3481a), (0x1afbfbf, 0x34021), (0x1afbfbf, 0x34201), (0x11b9bdf, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a242
    · exact n5a242
    · exact n5a17
    · exact n5a248
    · exact n5a242
    · exact n5a242
    · exact n5a136

set_option maxHeartbeats 2000000 in
theorem n5a250 : Node false ends5 0x11a37fa := by
  apply step 0 1 2 ![(0x19b9bdf, 0x4381a), (0x35bfb5b, 0x90a4b), (0x35bfb5b, 0x1384a), (0x19b9bdf, 0x4183a), (0x19b9bdf, 0x4281b), (0x1afbfbf, 0x41328), (0x35bfb5b, 0x1284b), (0x5e48eca0, 0x8cb9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a249
    · exact n5a245
    · exact n5a245
    · exact n5a249
    · exact n5a249
    · exact n5a242
    · exact n5a245
    · exact n5a217

set_option maxHeartbeats 2000000 in
theorem n5a251 : Node false ends5 0x12d39fd := by
  apply step 0 2 3 ![(0x11a37fa, 0x41238), (0x1afbfbf, 0x4031a), (0x1afbfbf, 0x2814b), (0x19b9bdf, 0x42039), (0x19b9bdf, 0x3401a), (0x35bfb5b, 0x3104a), (0x11a37fa, 0x32148), (0x1afbfbf, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a250
    · exact n5a242
    · exact n5a242
    · exact n5a249
    · exact n5a249
    · exact n5a245
    · exact n5a250
    · exact n5a242

set_option maxHeartbeats 2000000 in
theorem n5a252 : Node false ends5 0x12d3dfd := by
  apply step 0 1 3 ![(0x3dddfdd, 0x43029), (0x19b9bdf, 0x42039), (0x1afbfbf, 0x43120), (0x1afbfbf, 0x4013a), (0x19b9bdf, 0x34029), (0x11b4bfb, 0x34201), (0x12d39fd, 0x43210), (0x35bfb5b, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a249
    · exact n5a242
    · exact n5a242
    · exact n5a249
    · exact n5a138
    · exact n5a251
    · exact n5a245

set_option maxHeartbeats 2000000 in
theorem n5a253 : Node false ends5 0x13d3dfd := by
  apply step 0 1 3 ![(0x12d3dfd, 0x43210), (0x1afbfbf, 0x40329), (0x12d3dfd, 0x43120), (0x1afbfbf, 0x4013a), (0x12d3dfd, 0x34210), (0x11b5bfb, 0x34201), (0x12d3dfd, 0x34120), (0x11b5bfb, 0x34102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a252
    · exact n5a242
    · exact n5a252
    · exact n5a242
    · exact n5a252
    · exact n5a141
    · exact n5a252
    · exact n5a141

set_option maxHeartbeats 2000000 in
theorem n5a254 : Node false ends5 0x33c5ddc := by
  apply step 0 1 2 ![(0x3dddfdd, 0x43829), (0x35bfb5b, 0x394a), (0x35bfb5b, 0x81a4b), (0x35bfb5b, 0xc392), (0x19b9bdf, 0x23049), (0x35bfb5b, 0x294b), (0x13d3dfd, 0x23140), (0x35bfb5b, 0xc293)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a245
    · exact n5a245
    · exact n5a245
    · exact n5a249
    · exact n5a245
    · exact n5a253
    · exact n5a245

set_option maxHeartbeats 2000000 in
theorem n5a255 : Node false ends5 0x33f5ddd := by
  apply step 1 2 3 ![(0x33c5ddc, 0x43210), (0x35bfb5b, 0x32401), (0x1afbfbf, 0x20439), (0x1afbfbf, 0x2013c), (0x1afbfbf, 0x30429), (0x1afbfbf, 0x3012c), (0x19b9bdf, 0x32049), (0x13d3dfd, 0x32410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a254
    · exact n5a245
    · exact n5a242
    · exact n5a242
    · exact n5a242
    · exact n5a242
    · exact n5a249
    · exact n5a253

set_option maxHeartbeats 2000000 in
theorem n5a256 : Node false ends5 0x35bfbfb := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x18bd5df, 0x4103a), (0x1afbfbf, 0x41283), (0x35bfb5b, 0x43210), (0x1afbfbf, 0x34812), (0x3dddfdd, 0x40321), (0x3579bdf, 0x34128), (0x33f5ddd, 0x24301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a208
    · exact n5a169
    · exact n5a242
    · exact n5a245
    · exact n5a242
    · exact n5a208
    · exact n5a97
    · exact n5a255

set_option maxHeartbeats 2000000 in
theorem n5a257 : Node false ends5 0x1abcfef := by
  apply step 0 1 3 ![(0x35bfbfb, 0x8294b), (0x35bfbfb, 0x23940), (0x1abcdaf, 0x2849b), (0x35bfbfb, 0x43120), (0x1afbfbf, 0x3498a), (0x1abcdef, 0x43210), (0x11fa3bf, 0x23849), (0x11bf1fb, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a256
    · exact n5a256
    · exact n5a62
    · exact n5a256
    · exact n5a242
    · exact n5a66
    · exact n5a232
    · exact n5a65

set_option maxHeartbeats 2000000 in
theorem n5a258 : Node false ends5 0x357afff := by
  apply step 0 1 2 ![(0x35bfbfb, 0x32849), (0x35bfbfb, 0x4103a), (0x1abcdef, 0x143a0), (0x3579bdf, 0x43120), (0x35bfbfb, 0x43120), (0x1abcfef, 0x23498), (0x1afbfbf, 0x14230), (0x1afbfbf, 0x23418)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a256
    · exact n5a256
    · exact n5a66
    · exact n5a97
    · exact n5a256
    · exact n5a257
    · exact n5a242
    · exact n5a242

set_option maxHeartbeats 2000000 in
theorem n5a259 : Node false ends5 0x1afddaf := by
  apply step 0 1 4 ![(0x357afff, 0x9238c), (0x3dddfdd, 0x24389), (0x35bfbfb, 0x24831), (0x357afff, 0x30124), (0x357afff, 0x43928), (0x35bfbfb, 0x2489b), (0x357afff, 0x48213), (0x357afff, 0x43021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a258
    · exact n5a208
    · exact n5a256
    · exact n5a258
    · exact n5a258
    · exact n5a256
    · exact n5a258
    · exact n5a258

set_option maxHeartbeats 2000000 in
theorem n5a260 : Node false ends5 0x3dfdfdf := by
  apply step 0 1 3 ![(0x1afddaf, 0x2940b), (0x3dddfdd, 0x43210), (0x35bfb5b, 0x43128), (0x1abcfef, 0x24b9), (0x357afff, 0x32948), (0x1afbfbf, 0x34021), (0x35bfbfb, 0x34128), (0x357afff, 0x32041)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a259
    · exact n5a208
    · exact n5a245
    · exact n5a257
    · exact n5a258
    · exact n5a242
    · exact n5a256
    · exact n5a258

theorem n5a268 : Node false ends5 0x5386248 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a261 : Node false ends5 0x11b377f := by
  apply step 0 2 3 ![(0x3dfdfdf, 0x4183a), (0x3dfdfdf, 0x4103a), (0x3dfdfdf, 0x24183), (0x3dfdfdf, 0x41230), (0x3dfdfdf, 0x34182), (0x3dfdfdf, 0x41320), (0xe840fde8, 0x3ac98), (0x3dfdfdf, 0x32401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a260
    · exact n5a260
    · exact n5a260
    · exact n5a260
    · exact n5a260
    · exact n5a260
    · exact n5a55
    · exact n5a260

theorem n5a262 : Node false ends5 0xfee8e880 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5a263 : Node false ends5 0x11717ff := by
  apply step 0 1 2 ![(0x11b377f, 0x42130), (0x3dfdfdf, 0x43a1), (0x3dfdfdf, 0x143a0), (0x11b377f, 0x14302), (0x3dfdfdf, 0x24390), (0x11b377f, 0x24301), (0x11b377f, 0x24310), (0xfee8e880, 0x89abc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a261
    · exact n5a260
    · exact n5a260
    · exact n5a261
    · exact n5a260
    · exact n5a261
    · exact n5a261
    · exact n5a262

set_option maxHeartbeats 2000000 in
theorem n5a264 : Node false ends5 0x11f377f := by
  apply step 0 2 3 ![(0x11b377f, 0x43210), (0x11717ff, 0x41032), (0x3dfdfdf, 0x24183), (0x11b577f, 0x24103), (0x3dfdfdf, 0x34182), (0x11b577f, 0x34102), (0x11b377f, 0x34120), (0x11717ff, 0x32410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a261
    · exact n5a263
    · exact n5a260
    · exact n5a218
    · exact n5a260
    · exact n5a218
    · exact n5a261
    · exact n5a263

set_option maxHeartbeats 2000000 in
theorem n5a265 : Node false ends5 0x11f777f := by
  apply step 0 2 3 ![(0x3dfdfdf, 0x4183a), (0x3dfdfdf, 0x14b2), (0x3dfdfdf, 0x241b0), (0x11f737f, 0x42301), (0x3dfdfdf, 0x341a0), (0x11f737f, 0x43201), (0x11b377f, 0x34120), (0x11f377f, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a260
    · exact n5a260
    · exact n5a260
    · exact n5a220
    · exact n5a260
    · exact n5a220
    · exact n5a261
    · exact n5a264

set_option maxHeartbeats 2000000 in
theorem n5a266 : Node false ends5 0x11b37ff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x43928), (0x3dfdfdf, 0x32410), (0x3dfdfdf, 0x13482), (0x11f777f, 0x40213), (0x3dfdfdf, 0x42390), (0x11f777f, 0x31042), (0x11b2bff, 0x14238), (0x11b377f, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a260
    · exact n5a260
    · exact n5a260
    · exact n5a265
    · exact n5a260
    · exact n5a265
    · exact n5a222
    · exact n5a261

set_option maxHeartbeats 2000000 in
theorem n5a267 : Node false ends5 0x13f5f7f := by
  apply step 0 1 3 ![(0x3dfdfdf, 0x42839), (0x11b37ff, 0x42301), (0x3dfdfdf, 0x42138), (0x11f737f, 0x41302), (0x3dfdfdf, 0x34290), (0x12f777f, 0x34021), (0x11b37ff, 0x32410), (0x11f777f, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a260
    · exact n5a266
    · exact n5a260
    · exact n5a220
    · exact n5a260
    · exact n5a223
    · exact n5a266
    · exact n5a265

set_option maxHeartbeats 2000000 in
theorem n5a269 : Node false ends5 0x3586468 := by
  apply step 0 3 4 ![(0x5386248, 0x1243), (0x13f5f7f, 0xacb90), (0x13f5f7f, 0x318ca), (0x13f5f7f, 0x2314), (0x13f5f7f, 0x428b9), (0x13f5f7f, 0x1423), (0x3dfdfdf, 0x9a8c3), (0x13f5f7f, 0x43021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a268
    · exact n5a267
    · exact n5a267
    · exact n5a267
    · exact n5a267
    · exact n5a267
    · exact n5a260
    · exact n5a267

set_option maxHeartbeats 2000000 in
theorem n5a270 : Node false ends5 0x3587478 := by
  apply step 0 1 4 ![(0x3586468, 0x43210), (0x13f5f7f, 0x20341), (0x13f5f7f, 0x13c8a), (0x3dfdfdf, 0xabc90), (0x13f5f7f, 0xa89b4), (0x13f5f7f, 0x43021), (0x13f5f7f, 0x42130), (0x13f5f7f, 0x1423)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a269
    · exact n5a267
    · exact n5a267
    · exact n5a260
    · exact n5a267
    · exact n5a267
    · exact n5a267
    · exact n5a267

set_option maxHeartbeats 2000000 in
theorem n5a271 : Node false ends5 0x3587778 := by
  apply step 1 2 4 ![(0x3587478, 0x43210), (0x3dfdfdf, 0x130a4), (0x13f5f7f, 0x29bc), (0x13f5f7f, 0x13204), (0x13f5f7f, 0x34012), (0x13f5f7f, 0x10432), (0x3dfdfdf, 0x42093), (0x13f5f7f, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a270
    · exact n5a260
    · exact n5a267
    · exact n5a267
    · exact n5a267
    · exact n5a267
    · exact n5a260
    · exact n5a267

set_option maxHeartbeats 2000000 in
theorem n5a272 : Node false ends5 0x35a777a := by
  apply step 1 2 3 ![(0x3587778, 0x43210), (0x13f5f7f, 0x1423), (0x3dfdfdf, 0x24093), (0x13f5f7f, 0x42130), (0x13f5f7f, 0x43a89), (0x3dfdfdf, 0x134a0), (0x13f5f7f, 0x20341), (0x13f5f7f, 0x13204)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a271
    · exact n5a267
    · exact n5a260
    · exact n5a267
    · exact n5a267
    · exact n5a260
    · exact n5a267
    · exact n5a267

set_option maxHeartbeats 2000000 in
theorem n5a273 : Node false ends5 0x35f777f := by
  apply step 0 2 3 ![(0x35a777a, 0x43210), (0x13f5f7f, 0x10432), (0x13f5f7f, 0x42130), (0x1afbbbf, 0x2041b), (0x3dfdfdf, 0x314a0), (0x13f5f7f, 0x34012), (0x13f5f7f, 0x31240), (0x13f5f7f, 0x20341)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a272
    · exact n5a267
    · exact n5a267
    · exact n5a227
    · exact n5a260
    · exact n5a267
    · exact n5a267
    · exact n5a267

set_option maxHeartbeats 2000000 in
theorem n5a274 : Node false ends5 0x12f3b7f := by
  apply step 0 2 3 ![(0x35f777f, 0x32148), (0x35f777f, 0x32410), (0x35f777f, 0x28413), (0x35f777f, 0x20143), (0x35f777f, 0x38142), (0x35f777f, 0x30412), (0x35f777f, 0x41238), (0x35f777f, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a273
    · exact n5a273
    · exact n5a273
    · exact n5a273
    · exact n5a273
    · exact n5a273
    · exact n5a273
    · exact n5a273

set_option maxHeartbeats 2000000 in
theorem n5a275 : Node false ends5 0x12f3bff := by
  apply step 0 1 2 ![(0x35f777f, 0x3a489), (0x12d39fd, 0x43210), (0x35f777f, 0x23418), (0x3dfdfdf, 0x13402), (0x35f777f, 0x14328), (0x3dfdfdf, 0x24301), (0x35f777f, 0x43218), (0x12f3b7f, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a273
    · exact n5a251
    · exact n5a273
    · exact n5a260
    · exact n5a273
    · exact n5a260
    · exact n5a273
    · exact n5a274

set_option maxHeartbeats 2000000 in
theorem n5a276 : Node false ends5 0x35f77ff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x43829), (0x3dfdfdf, 0x43029), (0x19bcfdf, 0x134a0), (0x3dfdfdf, 0x104a3), (0x19bcfdf, 0x24390), (0x3dfdfdf, 0x20394), (0x12f3bff, 0x21438), (0x35f777f, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a260
    · exact n5a260
    · exact n5a230
    · exact n5a260
    · exact n5a230
    · exact n5a260
    · exact n5a275
    · exact n5a273

set_option maxHeartbeats 2000000 in
theorem n5a277 : Node false ends5 0x13fafff := by
  apply step 0 1 2 ![(0x35f77ff, 0x34812), (0x3dfdfdf, 0x43029), (0x35f77ff, 0x43128), (0x3dfdfdf, 0x43120), (0x35f77ff, 0x42183), (0x35f77ff, 0x32490), (0x35f77ff, 0x32481), (0x12f3bff, 0x32418)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a276
    · exact n5a260
    · exact n5a276
    · exact n5a260
    · exact n5a276
    · exact n5a276
    · exact n5a276
    · exact n5a275

set_option maxHeartbeats 2000000 in
theorem n5a278 : Node false ends5 0x33f5aaa := by
  apply step 0 1 2 ![(0x13fafff, 0x43218), (0x35f77ff, 0x34012), (0x13f9595, 0x41328), (0x13fafff, 0x1304a), (0x13fafff, 0x42318), (0x35f77ff, 0x24013), (0x13fafff, 0x13248), (0x1a9acfc, 0x2140b)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a277
    · exact n5a276
    · exact n5a121
    · exact n5a277
    · exact n5a277
    · exact n5a276
    · exact n5a277
    · exact n5a191

set_option maxHeartbeats 2000000 in
theorem n5a279 : Node false ends5 0x33cd5d4 := by
  apply step 0 1 2 ![(0x33f5aaa, 0xca90b), (0x13fafff, 0xa9c3), (0x35f77ff, 0xacb09), (0x35f77ff, 0xa0bc9), (0x35f77ff, 0x9cb0a), (0x35f77ff, 0x90bca), (0x33f5aaa, 0x42138), (0x13fafff, 0x321c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a278
    · exact n5a277
    · exact n5a276
    · exact n5a276
    · exact n5a276
    · exact n5a276
    · exact n5a278
    · exact n5a277

set_option maxHeartbeats 2000000 in
theorem n5a280 : Node false ends5 0x36a7f6a := by
  apply step 1 2 3 ![(0x33cd5d4, 0xb8a94), (0x18bd8fa, 0x140a3), (0x18bd8fa, 0x24093), (0x13fafff, 0x8b249), (0x13fafff, 0x43a81), (0x35f77ff, 0x31402), (0x35f77ff, 0x32401), (0x33f5aaa, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a279
    · exact n5a181
    · exact n5a181
    · exact n5a277
    · exact n5a277
    · exact n5a276
    · exact n5a276
    · exact n5a278

set_option maxHeartbeats 2000000 in
theorem n5a281 : Node false ends5 0x36e7f6e := by
  apply step 0 2 3 ![(0x36a7f6a, 0x43210), (0x35f77ff, 0x14032), (0x13fafff, 0x42138), (0x18bd9fb, 0x24093), (0x3dfdfdf, 0x43281), (0x13fafff, 0x3014a), (0x13fafff, 0x32148), (0x35f77ff, 0x23041)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a280
    · exact n5a276
    · exact n5a277
    · exact n5a240
    · exact n5a260
    · exact n5a277
    · exact n5a277
    · exact n5a276

set_option maxHeartbeats 2000000 in
theorem n5a282 : Node false ends5 0x37f7f7f := by
  apply step 0 1 3 ![(0x36e7f6e, 0x43210), (0x19bcfdf, 0x24b1), (0x13fafff, 0x41238), (0x1afbfbf, 0x1042b), (0x3dfdfdf, 0x34281), (0x13fafff, 0x30249), (0x13fafff, 0x31248), (0x35f77ff, 0x31402)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a281
    · exact n5a230
    · exact n5a277
    · exact n5a242
    · exact n5a260
    · exact n5a277
    · exact n5a277
    · exact n5a276

set_option maxHeartbeats 2000000 in
theorem n5a283 : Node false ends5 0x677eeff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x983a4), (0x18fb3bf, 0x34902), (0x18fb3bf, 0x43182), (0x3dfdfdf, 0x104a3), (0x37f7f7f, 0x98324), (0x3579bdf, 0x23490), (0x3579bdf, 0x24318), (0x37f7f7f, 0x10423)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a260
    · exact n5a173
    · exact n5a173
    · exact n5a260
    · exact n5a282
    · exact n5a97
    · exact n5a97
    · exact n5a282

set_option maxHeartbeats 2000000 in
theorem n5a284 : Node false ends5 0x35fafff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x34829), (0x3dfdfdf, 0x43029), (0x3579bdf, 0x34128), (0x3579bdf, 0x43120), (0x3dfdfdf, 0x43218), (0x3dfdfdf, 0x34210), (0x37f7f7f, 0x43218), (0x37f7f7f, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a260
    · exact n5a260
    · exact n5a97
    · exact n5a97
    · exact n5a260
    · exact n5a260
    · exact n5a282
    · exact n5a282

set_option maxHeartbeats 2000000 in
theorem n5a285 : Node false ends5 0x3ddf5d5 := by
  apply step 1 2 3 ![(0x37f7f7f, 0x9b0ac), (0x12fdd1d, 0xa10b4), (0x677eeff, 0x90b24), (0x35fafff, 0x42103), (0x35fafff, 0x304a1), (0x677eeff, 0xa0c31), (0x1acddfc, 0x9cb2), (0x677eeff, 0x30142)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a282
    · exact n5a155
    · exact n5a283
    · exact n5a284
    · exact n5a284
    · exact n5a283
    · exact n5a159
    · exact n5a283

set_option maxHeartbeats 2000000 in
theorem n5a286 : Node false ends5 0x676fefe := by
  apply step 0 2 3 ![(0x3ddf5d5, 0xa8b94), (0x3ddf5d5, 0xa9b84), (0x35fafff, 0x284b1), (0x35fafff, 0x40213), (0x1adddfd, 0x43128), (0x1abcbfb, 0x34092), (0x35bfb5b, 0x32849), (0x36e7f6e, 0x32401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a285
    · exact n5a285
    · exact n5a284
    · exact n5a284
    · exact n5a165
    · exact n5a150
    · exact n5a245
    · exact n5a281

set_option maxHeartbeats 2000000 in
theorem n5a287 : Node false ends5 0x777ffff := by
  apply step 0 1 2 ![(0x676fefe, 0x43210), (0x3dfdfdf, 0x43029), (0x3dfdfdf, 0x43128), (0x3dfdfdf, 0x104a3), (0x677eeff, 0x42310), (0x35fafff, 0x42031), (0x35fafff, 0x42130), (0x37f7f7f, 0x10423)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a286
    · exact n5a260
    · exact n5a260
    · exact n5a260
    · exact n5a283
    · exact n5a284
    · exact n5a284
    · exact n5a282

set_option maxHeartbeats 2000000 in
theorem n5a288 : Node false ends5 0x33fd5d5 := by
  apply step 1 2 3 ![(0x33cd5d4, 0x43210), (0x777ffff, 0x140ab), (0x777ffff, 0x2409b), (0x777ffff, 0xb0c21), (0x777ffff, 0x340a9), (0x777ffff, 0xa31c0), (0x777ffff, 0x932c0), (0x777ffff, 0x3210c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a279
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287

set_option maxHeartbeats 2000000 in
theorem n5a289 : Node false ends5 0x3d5ffd5 := by
  apply step 1 2 3 ![(0x33fd5d5, 0xb0a94), (0x777ffff, 0xa14b0), (0x777ffff, 0x924b0), (0x777ffff, 0xb0421), (0x777ffff, 0x340a9), (0x777ffff, 0x1a034), (0x777ffff, 0x29034), (0x33fd5d5, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a288
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a288

set_option maxHeartbeats 2000000 in
theorem n5a290 : Node false ends5 0x3cff555 := by
  apply step 1 2 3 ![(0x777ffff, 0x9b042), (0x777ffff, 0x1a043), (0x777ffff, 0xb29c0), (0x3d5ffd5, 0x14230), (0x3d5ffd5, 0x94320), (0x777ffff, 0xa31c0), (0x3d5ffd5, 0x34210), (0x3d5ffd5, 0x24390)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a289
    · exact n5a289
    · exact n5a287
    · exact n5a289
    · exact n5a289

set_option maxHeartbeats 2000000 in
theorem n5a291 : Node false ends5 0x3ddffdd := by
  apply step 0 2 3 ![(0x3cff555, 0xba984), (0x3d5ffd5, 0x43210), (0x777ffff, 0x2489b), (0x777ffff, 0x42031), (0x777ffff, 0x3418a), (0x777ffff, 0x94a3), (0x777ffff, 0x34128), (0x777ffff, 0x32041)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a290
    · exact n5a289
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287

set_option maxHeartbeats 2000000 in
theorem n5a292 : Node false ends5 0x7f7f7f7 := by
  apply step 0 2 3 ![(0x3ddffdd, 0x1a0b4), (0x3ddffdd, 0xa1b4), (0x3ddffdd, 0x42381), (0x777ffff, 0x14b2), (0x777ffff, 0x3418a), (0x777ffff, 0x34a1), (0x3ddffdd, 0x32481), (0x777ffff, 0x30124)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a291
    · exact n5a291
    · exact n5a291
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a291
    · exact n5a287

set_option maxHeartbeats 2000000 in
theorem n5a293 : Node false ends5 0xfffffff := by
  apply step 0 1 2 ![(0x7f7f7f7, 0x43298), (0x7f7f7f7, 0x43290), (0x7f7f7f7, 0x43218), (0x7f7f7f7, 0x43210), (0x777ffff, 0x24398), (0x777ffff, 0x24390), (0x777ffff, 0x24318), (0x777ffff, 0x24310)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a292
    · exact n5a292
    · exact n5a292
    · exact n5a292
    · exact n5a287
    · exact n5a287
    · exact n5a287
    · exact n5a287

set_option maxHeartbeats 2000000 in
theorem n5a294 : Node false ends5 0xffffffff := by
  apply step 0 1 2 ![(0xfffffff, 0xa9843), (0xfffffff, 0xa9043), (0xfffffff, 0xa1843), (0xfffffff, 0xa1043), (0xfffffff, 0x29843), (0xfffffff, 0x29043), (0xfffffff, 0x21843), (0xfffffff, 0x21043)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5a293
    · exact n5a293
    · exact n5a293
    · exact n5a293
    · exact n5a293
    · exact n5a293
    · exact n5a293
    · exact n5a293

theorem n5b77 : Node true ends5 0x75703708 := by
  exact last_node (by decide +kernel)

theorem n5b5 : Node true ends5 0xbb88f1d0 := by
  exact last_node (by decide +kernel)

theorem n5b18 : Node true ends5 0xfbd808d8 := by
  exact last_node (by decide +kernel)

theorem n5b23 : Node true ends5 0x77782038 := by
  exact last_node (by decide +kernel)

theorem n5b19 : Node true ends5 0x77782270 := by
  exact last_node (by decide +kernel)

theorem n5b16 : Node true ends5 0x71207f68 := by
  exact last_node (by decide +kernel)

theorem n5b11 : Node true ends5 0xfbd840d8 := by
  exact last_node (by decide +kernel)

theorem n5b0 : Node true ends5 0xfde04548 := by
  exact last_node (by decide +kernel)

theorem n5b6 : Node true ends5 0xfbd8e088 := by
  exact last_node (by decide +kernel)

theorem n5b1 : Node true ends5 0xfbd0b888 := by
  exact last_node (by decide +kernel)

theorem n5b4 : Node true ends5 0xddc0f8a8 := by
  exact last_node (by decide +kernel)

theorem n5b2 : Node true ends5 0x1d087f68 := by
  exact last_node (by decide +kernel)

theorem n5b3 : Node true ends5 0xfde84d08 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b7 : Node true ends5 0x12dc5fd := by
  apply step 0 1 4 ![(0xbb88f1d0, 0x4b18a), (0xfde04548, 0x8cab9), (0xfbd8e088, 0xa9b0c), (0xfbd0b888, 0x9abc8), (0xddc0f8a8, 0x2b1c8), (0xfbd0b888, 0x1cba8), (0x1d087f68, 0x3c0a9), (0xfde84d08, 0xc81b2)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b5
    · exact n5b0
    · exact n5b6
    · exact n5b1
    · exact n5b4
    · exact n5b1
    · exact n5b2
    · exact n5b3

theorem n5b8 : Node true ends5 0xfbd880d8 := by
  exact last_node (by decide +kernel)

theorem n5b9 : Node true ends5 0xfbc8a098 := by
  exact last_node (by decide +kernel)

theorem n5b10 : Node true ends5 0xfde8c0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b12 : Node true ends5 0x13d8ddd := by
  apply step 0 2 4 ![(0xfbd840d8, 0x10b4a), (0x12dc5fd, 0x39a4), (0xbb88f1d0, 0xcab01), (0xddc0f8a8, 0xcab89), (0xfbd880d8, 0xb2c10), (0xfbd880d8, 0xc1b8a), (0xfbc8a098, 0xa8b1c), (0xfde8c0a8, 0xc1ba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b11
    · exact n5b7
    · exact n5b5
    · exact n5b4
    · exact n5b8
    · exact n5b8
    · exact n5b9
    · exact n5b10

theorem n5b13 : Node true ends5 0x74107778 := by
  exact last_node (by decide +kernel)

theorem n5b14 : Node true ends5 0x7210fbd8 := by
  exact last_node (by decide +kernel)

theorem n5b15 : Node true ends5 0xd840fee8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b17 : Node true ends5 0x11b95bf := by
  apply step 1 2 3 ![(0x71207f68, 0xcb9a), (0xfbd840d8, 0xc2983), (0x13d8ddd, 0x14283), (0x74107778, 0x4a903), (0x12dc5fd, 0x340a1), (0x7210fbd8, 0x4b920), (0xddc0f8a8, 0xcab9), (0xd840fee8, 0x1cba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b16
    · exact n5b11
    · exact n5b12
    · exact n5b13
    · exact n5b7
    · exact n5b14
    · exact n5b4
    · exact n5b15

theorem n5b21 : Node true ends5 0xfbd80118 := by
  exact last_node (by decide +kernel)

theorem n5b22 : Node true ends5 0x3a287f40 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b24 : Node true ends5 0x12cf1e4 := by
  apply step 0 1 4 ![(0x77782038, 0x2cb98), (0x77782270, 0xb1842), (0xfbd808d8, 0xb4298), (0x11b95bf, 0x3014a), (0xfbd808d8, 0x20c1b), (0xfbd808d8, 0xc2183), (0xfbd80118, 0xc1238), (0x3a287f40, 0xacb98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b23
    · exact n5b19
    · exact n5b18
    · exact n5b17
    · exact n5b18
    · exact n5b18
    · exact n5b21
    · exact n5b22

set_option maxHeartbeats 2000000 in
theorem n5b20 : Node true ends5 0x7bacf := by
  apply step 0 1 2 ![(0x11b95bf, 0x48923), (0xfbd808d8, 0xc2b10), (0x71207f68, 0x40b29), (0x7210fbd8, 0x39c8a), (0xfbd808d8, 0xa9bc0), (0x77782270, 0xc1a38), (0xfbd840d8, 0xc0a93), (0xfbd8e088, 0xc9ab8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b17
    · exact n5b18
    · exact n5b16
    · exact n5b14
    · exact n5b18
    · exact n5b19
    · exact n5b11
    · exact n5b6

set_option maxHeartbeats 2000000 in
theorem n5b25 : Node true ends5 0x13dcddd := by
  apply step 0 2 3 ![(0x12cf1e4, 0x43120), (0xfbd840d8, 0xc18b2), (0xfbd808d8, 0xa8b1c), (0x12dc5fd, 0x29b4), (0x7bacf, 0x394a8), (0x12dc5fd, 0x39a4), (0x13d8ddd, 0x43210), (0x11b95bf, 0x30249)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b24
    · exact n5b11
    · exact n5b18
    · exact n5b7
    · exact n5b20
    · exact n5b7
    · exact n5b12
    · exact n5b17

theorem n5b26 : Node true ends5 0x5310fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b27 : Node true ends5 0x11bd35f := by
  apply step 0 1 3 ![(0xfbd840d8, 0xa0c39), (0x71207f68, 0x48a31), (0xfbd840d8, 0xc39a0), (0x13dcddd, 0x143a0), (0x5310fbd8, 0x3ca98), (0x5310fbd8, 0x4b821), (0x13dcddd, 0x14382), (0xfbd8e088, 0xc89ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b11
    · exact n5b16
    · exact n5b11
    · exact n5b25
    · exact n5b26
    · exact n5b26
    · exact n5b25
    · exact n5b6

set_option maxHeartbeats 2000000 in
theorem n5b28 : Node true ends5 0x11bb35f := by
  apply step 0 1 2 ![(0xfbd8e088, 0xb0c29), (0x11bd35f, 0x42301), (0x71207f68, 0x49b20), (0x7210fbd8, 0x48932), (0x13dcddd, 0x240b1), (0x11bd35f, 0x43210), (0x7210fbd8, 0x4a930), (0xfbd8e088, 0xc89ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b6
    · exact n5b27
    · exact n5b16
    · exact n5b14
    · exact n5b25
    · exact n5b27
    · exact n5b14
    · exact n5b6

theorem n5b33 : Node true ends5 0x3a08fbd8 := by
  exact last_node (by decide +kernel)

theorem n5b35 : Node true ends5 0x1b10fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b36 : Node true ends5 0x11fa24e := by
  apply step 0 1 2 ![(0x13dcddd, 0x839c2), (0x11bd35f, 0x42301), (0x11bb35f, 0x43210), (0x3a08fbd8, 0x1ba0c), (0x3a08fbd8, 0x8bc9a), (0x1b10fbd8, 0x3a184), (0x11bd35f, 0x823c1), (0x11bb35f, 0x3182c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b25
    · exact n5b27
    · exact n5b28
    · exact n5b33
    · exact n5b33
    · exact n5b35
    · exact n5b27
    · exact n5b28

theorem n5b34 : Node true ends5 0xac20fee8 := by
  exact last_node (by decide +kernel)

theorem n5b29 : Node true ends5 0xfce8a980 := by
  exact last_node (by decide +kernel)

theorem n5b30 : Node true ends5 0x7110fbd8 := by
  exact last_node (by decide +kernel)

theorem n5b31 : Node true ends5 0xfee8e088 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b32 : Node true ends5 0x11787f7 := by
  apply step 0 1 3 ![(0x11bb35f, 0x23948), (0x11bd35f, 0x41203), (0x11bd35f, 0x40213), (0xfce8a980, 0x8cab9), (0x11bb35f, 0x42130), (0x7110fbd8, 0x48b21), (0x7110fbd8, 0x49b20), (0xfee8e088, 0x9a8bc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b28
    · exact n5b27
    · exact n5b27
    · exact n5b29
    · exact n5b28
    · exact n5b30
    · exact n5b30
    · exact n5b31

set_option maxHeartbeats 2000000 in
theorem n5b37 : Node true ends5 0x11fb35f := by
  apply step 0 1 4 ![(0x11fa24e, 0x43210), (0x3a08fbd8, 0x38a1c), (0x3a08fbd8, 0x29b0c), (0xac20fee8, 0x9bca), (0x7bacf, 0x43289), (0x11bd35f, 0x42301), (0x11bb35f, 0x43210), (0x11787f7, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b36
    · exact n5b33
    · exact n5b33
    · exact n5b34
    · exact n5b20
    · exact n5b27
    · exact n5b28
    · exact n5b32

theorem n5b38 : Node true ends5 0xfbd81350 := by
  exact last_node (by decide +kernel)

theorem n5b39 : Node true ends5 0xfbd82098 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b40 : Node true ends5 0x12fc5dd := by
  apply step 0 1 2 ![(0x11fb35f, 0x34920), (0x13dcddd, 0x43210), (0xfbd840d8, 0xc2b98), (0x3a08fbd8, 0x3892c), (0xfbd81350, 0xb1a40), (0xfbd0b888, 0xa8b1c), (0xfbd82098, 0xa8b1c), (0xddc0f8a8, 0x9ba8c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b37
    · exact n5b25
    · exact n5b11
    · exact n5b33
    · exact n5b38
    · exact n5b1
    · exact n5b39
    · exact n5b4

theorem n5b44 : Node true ends5 0x7f684068 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b41 : Node true ends5 0x12d8dfd := by
  apply step 0 1 4 ![(0x12fc5dd, 0x23489), (0x13dcddd, 0x43210), (0xfbd8e088, 0xa9b0c), (0x11fb35f, 0x32049), (0xddc0f8a8, 0xbc1a), (0xfbd8e088, 0xc1b8a), (0xfbd82098, 0xc1b8a), (0xfbd880d8, 0xc1b8a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b40
    · exact n5b25
    · exact n5b6
    · exact n5b37
    · exact n5b4
    · exact n5b6
    · exact n5b39
    · exact n5b8

theorem n5b42 : Node true ends5 0xfec8e0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b43 : Node true ends5 0x11b93df := by
  apply step 0 2 3 ![(0x11fb35f, 0x1384a), (0x12fc5dd, 0x143a0), (0x12fc5dd, 0x14382), (0x11fb35f, 0x43210), (0x12d8dfd, 0x341a0), (0x5310fbd8, 0x4b821), (0xddc0f8a8, 0xcba9), (0xfec8e0a8, 0x98cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b37
    · exact n5b40
    · exact n5b40
    · exact n5b37
    · exact n5b41
    · exact n5b26
    · exact n5b4
    · exact n5b42

set_option maxHeartbeats 2000000 in
theorem n5b45 : Node true ends5 0x119f2d8 := by
  apply step 0 2 3 ![(0x13dcddd, 0x41328), (0x12fc5dd, 0xb49a), (0x12fc5dd, 0x41328), (0x77782038, 0xc290b), (0x7f684068, 0xc2b90), (0x12fc5dd, 0x40329), (0x11b93df, 0x1384a), (0x12d8dfd, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b25
    · exact n5b40
    · exact n5b40
    · exact n5b23
    · exact n5b44
    · exact n5b40
    · exact n5b43
    · exact n5b41

set_option maxHeartbeats 2000000 in
theorem n5b46 : Node true ends5 0x12fcddd := by
  apply step 0 2 3 ![(0x119f2d8, 0x42138), (0x13dcddd, 0x43210), (0xfbd808d8, 0xa8b1c), (0xfbd8e088, 0xab8c1), (0x7bacf, 0x3498a), (0x12fc5dd, 0x43210), (0x12d8dfd, 0x23489), (0x11b93df, 0x32049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b45
    · exact n5b25
    · exact n5b18
    · exact n5b6
    · exact n5b20
    · exact n5b40
    · exact n5b41
    · exact n5b43

set_option maxHeartbeats 2000000 in
theorem n5b47 : Node true ends5 0x18bf0fb := by
  apply step 0 1 3 ![(0xbb88f1d0, 0x3c0a9), (0xfbd808d8, 0xc28b1), (0xfbd808d8, 0xc29b0), (0x12fcddd, 0x40123), (0x7110fbd8, 0x3c0a9), (0xbb88f1d0, 0x8cba9), (0x3a08fbd8, 0x3c0a9), (0xfbd840d8, 0xb0c9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b5
    · exact n5b18
    · exact n5b18
    · exact n5b46
    · exact n5b30
    · exact n5b5
    · exact n5b33
    · exact n5b11

theorem n5b48 : Node true ends5 0xfde820e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b49 : Node true ends5 0x18bf2ba := by
  apply step 0 2 3 ![(0x18bf0fb, 0x4821b), (0x12fcddd, 0xa1b04), (0xfbd81350, 0xc0932), (0x12fcddd, 0x41328), (0xfde820e8, 0xc209b), (0x18bf0fb, 0x43210), (0x12fcddd, 0x138a4), (0x13dcddd, 0x34201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b47
    · exact n5b46
    · exact n5b38
    · exact n5b46
    · exact n5b48
    · exact n5b47
    · exact n5b46
    · exact n5b25

theorem n5b50 : Node true ends5 0xfbd8d840 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b51 : Node true ends5 0x11f939b := by
  apply step 0 2 3 ![(0x12fcddd, 0x14382), (0x18bf2ba, 0x13a48), (0x18bf2ba, 0x1384a), (0x18bf0fb, 0x1284b), (0xfbd880d8, 0xba9c0), (0x18bf0fb, 0x1384a), (0xfbd0b888, 0xa9b0c), (0xfbd8d840, 0xba9c0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b46
    · exact n5b49
    · exact n5b49
    · exact n5b47
    · exact n5b8
    · exact n5b47
    · exact n5b1
    · exact n5b50

set_option maxHeartbeats 2000000 in
theorem n5b52 : Node true ends5 0x12dcdad := by
  apply step 0 1 4 ![(0x18bf2ba, 0x24831), (0x18bf0fb, 0x2983c), (0x12fcddd, 0x23489), (0xfde820e8, 0x8cba9), (0x11f939b, 0x34920), (0xfde820e8, 0xa8cb1), (0xfbd880d8, 0xc1ab0), (0x18bf0fb, 0x24831)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b49
    · exact n5b47
    · exact n5b46
    · exact n5b48
    · exact n5b51
    · exact n5b48
    · exact n5b8
    · exact n5b47

set_option maxHeartbeats 2000000 in
theorem n5b53 : Node true ends5 0x189f2d8 := by
  apply step 0 2 3 ![(0x12dcdad, 0x9b40a), (0x18bf2ba, 0xab10c), (0x18bf2ba, 0x8b12c), (0x12fcddd, 0x41328), (0x7f684068, 0xc2b09), (0x18bf2ba, 0x43201), (0x11f939b, 0x1384a), (0x12dcdad, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b52
    · exact n5b49
    · exact n5b49
    · exact n5b46
    · exact n5b44
    · exact n5b49
    · exact n5b51
    · exact n5b52

set_option maxHeartbeats 2000000 in
theorem n5b54 : Node true ends5 0x18bf2fa := by
  apply step 0 1 3 ![(0x18bf0fb, 0x84b12), (0x189f2d8, 0x43210), (0x18bf2ba, 0x43210), (0x12fcddd, 0x41328), (0x12fcddd, 0xa3814), (0x18bf0fb, 0x43210), (0x11f939b, 0x1384a), (0x12dcdad, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b47
    · exact n5b53
    · exact n5b49
    · exact n5b46
    · exact n5b46
    · exact n5b47
    · exact n5b51
    · exact n5b52

theorem n5b57 : Node true ends5 0x77780248 := by
  exact last_node (by decide +kernel)

theorem n5b55 : Node true ends5 0xe840fde8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b56 : Node true ends5 0x1b2f3f := by
  apply step 0 1 3 ![(0x18bf2fa, 0x82b1c), (0x12fcddd, 0x34289), (0x12fcddd, 0x182b4), (0x18bf2fa, 0x12b8c), (0x12fcddd, 0x38492), (0x18bf2fa, 0x3498a), (0x11fb35f, 0x83142), (0xe840fde8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b54
    · exact n5b46
    · exact n5b46
    · exact n5b54
    · exact n5b46
    · exact n5b54
    · exact n5b37
    · exact n5b55

set_option maxHeartbeats 2000000 in
theorem n5b58 : Node true ends5 0x198f2d8 := by
  apply step 1 2 4 ![(0x18bf2fa, 0xa9c0b), (0x12fcddd, 0xa18c3), (0x77780248, 0x1bca8), (0x12fcddd, 0x3140a), (0x1b2f3f, 0x43a89), (0x11fb35f, 0x14a38), (0x18bf2fa, 0x492b0), (0x12fcddd, 0x41328)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b54
    · exact n5b46
    · exact n5b57
    · exact n5b46
    · exact n5b56
    · exact n5b37
    · exact n5b54
    · exact n5b46

set_option maxHeartbeats 2000000 in
theorem n5b59 : Node true ends5 0x198f3d8 := by
  apply step 0 2 4 ![(0x198f2d8, 0x43210), (0x18bf2fa, 0xa93c), (0x11fb35f, 0x1384a), (0x12fcddd, 0x3140a), (0x12fcddd, 0x8a41b), (0x1b10fbd8, 0x42301), (0x12fcddd, 0x9b40a), (0xfbd80118, 0xc3210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b58
    · exact n5b54
    · exact n5b37
    · exact n5b46
    · exact n5b46
    · exact n5b35
    · exact n5b46
    · exact n5b21

set_option maxHeartbeats 2000000 in
theorem n5b60 : Node true ends5 0x79adf := by
  apply step 1 2 3 ![(0x198f3d8, 0x42103), (0xfde820e8, 0xc092b), (0x12fcddd, 0x249b8), (0x18bf0fb, 0x24b89), (0xfde820e8, 0xbac81), (0x11fb35f, 0x41230), (0x3a08fbd8, 0x4b10a), (0xfec8e0a8, 0x98bac)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b59
    · exact n5b48
    · exact n5b46
    · exact n5b47
    · exact n5b48
    · exact n5b37
    · exact n5b33
    · exact n5b42

set_option maxHeartbeats 2000000 in
theorem n5b61 : Node true ends5 0x1aecfee := by
  apply step 0 2 3 ![(0x18bf0fb, 0x84b21), (0x198f3d8, 0x43120), (0x13dcddd, 0x829b4), (0x79adf, 0x2490b), (0x1b2f3f, 0x3489a), (0x18bf2fa, 0x34021), (0x11fb35f, 0x23849), (0x12fcddd, 0x32409)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b47
    · exact n5b59
    · exact n5b25
    · exact n5b60
    · exact n5b56
    · exact n5b54
    · exact n5b37
    · exact n5b46

set_option maxHeartbeats 2000000 in
theorem n5b62 : Node true ends5 0x1abcdaf := by
  apply step 1 2 4 ![(0x1aecfee, 0x3920c), (0x1aecfee, 0x814ba), (0xfbd81350, 0xacb98), (0x1aecfee, 0x281cb), (0x1aecfee, 0x439a0), (0xfbd808d8, 0xc1ab0), (0x5310fbd8, 0x2cb98), (0xfbd880d8, 0xc1ab0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b61
    · exact n5b61
    · exact n5b38
    · exact n5b61
    · exact n5b61
    · exact n5b18
    · exact n5b26
    · exact n5b8

set_option maxHeartbeats 2000000 in
theorem n5b63 : Node true ends5 0x18bf1fb := by
  apply step 0 1 3 ![(0x1aecfee, 0x4812b), (0x1abcdaf, 0x43021), (0x1abcdaf, 0x43120), (0x1abcdaf, 0x4132), (0x1abcdaf, 0x84312), (0xbb88f1d0, 0xabc89), (0x3a08fbd8, 0x3c0a9), (0xfbd840d8, 0xb0c9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b61
    · exact n5b62
    · exact n5b62
    · exact n5b62
    · exact n5b62
    · exact n5b5
    · exact n5b33
    · exact n5b11

set_option maxHeartbeats 2000000 in
theorem n5b64 : Node true ends5 0x11fb1bf := by
  apply step 0 1 4 ![(0x18bf1fb, 0x31a84), (0x18bf1fb, 0x394a), (0x18bf1fb, 0x1384a), (0x1aecfee, 0x1248b), (0x18bf1fb, 0x34a89), (0x1abcdaf, 0x314a8), (0x7210fbd8, 0x4b920), (0x7110fbd8, 0x4b920)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b63
    · exact n5b63
    · exact n5b63
    · exact n5b61
    · exact n5b63
    · exact n5b62
    · exact n5b14
    · exact n5b30

set_option maxHeartbeats 2000000 in
theorem n5b65 : Node true ends5 0x11bf1fb := by
  apply step 0 1 3 ![(0x18bf1fb, 0x41283), (0x18bf1fb, 0x4932), (0x18bf1fb, 0x14832), (0x1aecfee, 0x1a0bc), (0x11fb1bf, 0x34a10), (0x1abcdaf, 0x41328), (0xfde84d08, 0xc92b0), (0x11fb1bf, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b63
    · exact n5b63
    · exact n5b63
    · exact n5b61
    · exact n5b64
    · exact n5b62
    · exact n5b3
    · exact n5b64

set_option maxHeartbeats 2000000 in
theorem n5b66 : Node true ends5 0x1abcdef := by
  apply step 0 2 3 ![(0x18bf1fb, 0x84b21), (0x18bf1fb, 0x43102), (0x1abcdaf, 0x43210), (0x11bf1fb, 0x42138), (0x1aecfee, 0x3920c), (0x18bf1fb, 0x34021), (0x11fb1bf, 0x23849), (0x11bf1fb, 0x32049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b63
    · exact n5b63
    · exact n5b62
    · exact n5b65
    · exact n5b61
    · exact n5b63
    · exact n5b64
    · exact n5b65

theorem n5b80 : Node true ends5 0x3a10fbd8 := by
  exact last_node (by decide +kernel)

theorem n5b70 : Node true ends5 0x7f682260 := by
  exact last_node (by decide +kernel)

theorem n5b75 : Node true ends5 0xfaa80ce8 := by
  exact last_node (by decide +kernel)

theorem n5b72 : Node true ends5 0xfbd8e240 := by
  exact last_node (by decide +kernel)

theorem n5b67 : Node true ends5 0xfbd0a8c8 := by
  exact last_node (by decide +kernel)

theorem n5b68 : Node true ends5 0xfbd8a0c8 := by
  exact last_node (by decide +kernel)

theorem n5b69 : Node true ends5 0xfec8a2e0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b71 : Node true ends5 0x12f753f := by
  apply step 0 1 4 ![(0x7f682260, 0xabc89), (0x1aecfee, 0x301ac), (0x1abcdef, 0x3120c), (0xfbd0a8c8, 0xc89ba), (0x1abcdef, 0x341a8), (0x1aecfee, 0x4218b), (0xfbd8a0c8, 0xc89ba), (0xfec8a2e0, 0xa89bc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b70
    · exact n5b61
    · exact n5b66
    · exact n5b67
    · exact n5b66
    · exact n5b61
    · exact n5b68
    · exact n5b69

theorem n5b73 : Node true ends5 0xfe88e2e0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b74 : Node true ends5 0x11babfb := by
  apply step 1 2 3 ![(0x3a287f40, 0x8cba9), (0x1abcdef, 0x143a0), (0x1aecfee, 0x42309), (0xfbd8e240, 0xa9c0b), (0x12f753f, 0x14832), (0xfbd8e240, 0xb9c0a), (0x12f753f, 0x41238), (0xfe88e2e0, 0xc9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b22
    · exact n5b66
    · exact n5b61
    · exact n5b72
    · exact n5b71
    · exact n5b72
    · exact n5b71
    · exact n5b73

set_option maxHeartbeats 2000000 in
theorem n5b76 : Node true ends5 0x11b57df := by
  apply step 1 2 3 ![(0xfaa80ce8, 0x1ba8c), (0x1aecfee, 0x4138a), (0x1abcdef, 0x24398), (0x1aecfee, 0x2039c), (0x11babfb, 0x3094a), (0x12f753f, 0x42130), (0x11babfb, 0x23049), (0xfec8e0a8, 0x98cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b75
    · exact n5b61
    · exact n5b66
    · exact n5b61
    · exact n5b74
    · exact n5b71
    · exact n5b74
    · exact n5b42

set_option maxHeartbeats 2000000 in
theorem n5b78 : Node true ends5 0x12c757c := by
  apply step 0 1 4 ![(0x75703708, 0x21034), (0x7f682260, 0x8cb9a), (0x11b57df, 0x12384), (0x12f753f, 0x34012), (0x12f753f, 0x439a0), (0x1abcdef, 0x40923), (0x11babfb, 0x41238), (0x11b57df, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b77
    · exact n5b70
    · exact n5b76
    · exact n5b71
    · exact n5b71
    · exact n5b66
    · exact n5b74
    · exact n5b76

set_option maxHeartbeats 2000000 in
theorem n5b79 : Node true ends5 0x12f757f := by
  apply step 1 2 3 ![(0x12c757c, 0x43210), (0x11b57df, 0x104a3), (0x1aecfee, 0x4218b), (0x12f753f, 0x43210), (0x1abcdef, 0x4318a), (0x11babfb, 0x3104a), (0x1aecfee, 0x301ac), (0x11b57df, 0x31402)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b78
    · exact n5b76
    · exact n5b61
    · exact n5b71
    · exact n5b66
    · exact n5b74
    · exact n5b61
    · exact n5b76

set_option maxHeartbeats 2000000 in
theorem n5b81 : Node true ends5 0x12dd1fd := by
  apply step 0 1 4 ![(0x1abcdef, 0x932c0), (0x77782270, 0xbac09), (0x3a10fbd8, 0x1bc8a), (0x12f757f, 0x34012), (0xfde820e8, 0xc8b21), (0x1abcdef, 0x40329), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b66
    · exact n5b19
    · exact n5b80
    · exact n5b79
    · exact n5b48
    · exact n5b66
    · exact n5b61
    · exact n5b79

set_option maxHeartbeats 2000000 in
theorem n5b82 : Node true ends5 0x12db1fd := by
  apply step 0 1 4 ![(0x3a10fbd8, 0x30a1c), (0x12dd1fd, 0x43210), (0x3a10fbd8, 0x1bc8a), (0x12f757f, 0x34012), (0x1abcdef, 0xa3401), (0x1abcdef, 0x43021), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b80
    · exact n5b81
    · exact n5b80
    · exact n5b79
    · exact n5b66
    · exact n5b66
    · exact n5b61
    · exact n5b79

set_option maxHeartbeats 2000000 in
theorem n5b83 : Node true ends5 0x11bb5bb := by
  apply step 1 2 3 ![(0x1aecfee, 0x43021), (0x12f757f, 0x4130a), (0x12db1fd, 0x14823), (0x1aecfee, 0x1248b), (0x12dd1fd, 0x34a01), (0x12dd1fd, 0x138a4), (0x12f757f, 0x41328), (0x12f757f, 0x13240)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b61
    · exact n5b79
    · exact n5b82
    · exact n5b61
    · exact n5b81
    · exact n5b81
    · exact n5b79
    · exact n5b79

set_option maxHeartbeats 2000000 in
theorem n5b84 : Node true ends5 0x12cf1ec := by
  apply step 0 1 4 ![(0x75703708, 0x2bc98), (0x12dd1fd, 0x43210), (0x12db1fd, 0x43210), (0x11bb5bb, 0x3014a), (0x1abcdef, 0x9a4b0), (0x12db1fd, 0x492b0), (0x1aecfee, 0x41328), (0x12f757f, 0x4013a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b77
    · exact n5b81
    · exact n5b82
    · exact n5b83
    · exact n5b66
    · exact n5b82
    · exact n5b61
    · exact n5b79

set_option maxHeartbeats 2000000 in
theorem n5b85 : Node true ends5 0x12df1fd := by
  apply step 0 1 3 ![(0x12cf1ec, 0x43210), (0x12db1fd, 0x40293), (0x1abcdef, 0x43120), (0x12dd1fd, 0x41230), (0x11bb5bb, 0x3984a), (0x12dd1fd, 0x43210), (0x12db1fd, 0x43210), (0x11bb5bb, 0x3014a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b84
    · exact n5b82
    · exact n5b66
    · exact n5b81
    · exact n5b83
    · exact n5b81
    · exact n5b82
    · exact n5b83

set_option maxHeartbeats 2000000 in
theorem n5b86 : Node true ends5 0x18bd1af := by
  apply step 0 1 2 ![(0x12df1fd, 0x84b9a), (0x1abcdef, 0x34012), (0x1abcdef, 0x43120), (0x12df1fd, 0x14a38), (0x1abcdef, 0x43210), (0x1b10fbd8, 0x2cb98), (0x3a10fbd8, 0x4b920), (0x12df1fd, 0x24b10)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b85
    · exact n5b66
    · exact n5b66
    · exact n5b85
    · exact n5b66
    · exact n5b35
    · exact n5b80
    · exact n5b85

set_option maxHeartbeats 2000000 in
theorem n5b87 : Node true ends5 0x13d8dad := by
  apply step 0 1 4 ![(0x18bd1af, 0x32948), (0x1abcdef, 0x32948), (0xfbd0b888, 0x9bac0), (0x12df1fd, 0x3a94), (0x12f757f, 0x84239), (0x12f757f, 0x40239), (0x12df1fd, 0x43120), (0x1abcdef, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b86
    · exact n5b66
    · exact n5b1
    · exact n5b85
    · exact n5b79
    · exact n5b79
    · exact n5b85
    · exact n5b66

theorem n5b89 : Node true ends5 0xf1503398 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b90 : Node true ends5 0x183df90 := by
  apply step 0 2 3 ![(0x12f757f, 0xb8a14), (0x13d8dad, 0x9042b), (0x18bd1af, 0x24983), (0x12df1fd, 0xb1ca8), (0xf1503398, 0x1204b), (0x18bd1af, 0x1a4b0), (0x13d8dad, 0x8142b), (0xf1503398, 0x3ac10)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b79
    · exact n5b87
    · exact n5b86
    · exact n5b85
    · exact n5b89
    · exact n5b86
    · exact n5b87
    · exact n5b89

set_option maxHeartbeats 2000000 in
theorem n5b88 : Node true ends5 0x11bd39b := by
  apply step 0 2 3 ![(0x12df1fd, 0x41238), (0x12df1fd, 0x49ba), (0x18bd1af, 0x41238), (0x1abcdef, 0x41238), (0x13d8dad, 0x341a0), (0x1abcdef, 0x41328), (0x12f757f, 0x14832), (0x12f757f, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b85
    · exact n5b85
    · exact n5b86
    · exact n5b66
    · exact n5b87
    · exact n5b66
    · exact n5b79
    · exact n5b79

set_option maxHeartbeats 2000000 in
theorem n5b91 : Node true ends5 0x7b1cf := by
  apply step 0 1 2 ![(0x11bd39b, 0x48932), (0x11bd39b, 0x40239), (0x13d8dad, 0x84312), (0xfde820e8, 0xc2b98), (0x12df1fd, 0x34a18), (0x12df1fd, 0x24903), (0x11bd39b, 0x41023), (0x12df1fd, 0x24b98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b88
    · exact n5b88
    · exact n5b87
    · exact n5b48
    · exact n5b85
    · exact n5b85
    · exact n5b88
    · exact n5b85

set_option maxHeartbeats 2000000 in
theorem n5b92 : Node true ends5 0x18bf1f5 := by
  apply step 0 1 3 ![(0x183df90, 0x42839), (0x1abcdef, 0x43021), (0x1abcdef, 0x1a38c), (0x12f757f, 0x1a430), (0x7b1cf, 0x34a89), (0x18bd1af, 0x34012), (0x13d8dad, 0x1348a), (0x11bd39b, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b90
    · exact n5b66
    · exact n5b66
    · exact n5b79
    · exact n5b91
    · exact n5b86
    · exact n5b87
    · exact n5b88

set_option maxHeartbeats 2000000 in
theorem n5b93 : Node true ends5 0x13d89b9 := by
  apply step 0 2 4 ![(0x1abcdef, 0x93c02), (0x18bf1f5, 0x1384a), (0x18bf1f5, 0x23849), (0x3a10fbd8, 0x28b1c), (0x18bf1f5, 0x8413a), (0x1abcdef, 0x4031a), (0x1aecfee, 0x42318), (0x12f757f, 0x40239)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b66
    · exact n5b92
    · exact n5b92
    · exact n5b80
    · exact n5b92
    · exact n5b66
    · exact n5b61
    · exact n5b79

set_option maxHeartbeats 2000000 in
theorem n5b94 : Node true ends5 0x1a9ccb8 := by
  apply step 0 2 3 ![(0x12df1fd, 0x84b12), (0x18bf1f5, 0x4138a), (0x18bf1f5, 0x82b94), (0x13d89b9, 0x42031), (0x3a10fbd8, 0x82b1c), (0x18bf1f5, 0x34021), (0xf1503398, 0x2cb98), (0x1aecfee, 0x23490)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b85
    · exact n5b92
    · exact n5b92
    · exact n5b93
    · exact n5b80
    · exact n5b92
    · exact n5b89
    · exact n5b61

set_option maxHeartbeats 2000000 in
theorem n5b95 : Node true ends5 0x7b3c7 := by
  apply step 0 2 3 ![(0x13d89b9, 0x84312), (0x13d89b9, 0x249b8), (0x12f757f, 0x42318), (0x12df1fd, 0x42390), (0x12df1fd, 0x43281), (0x18bf1f5, 0x34a89), (0x18bf1f5, 0x24930), (0x12df1fd, 0x24903)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b93
    · exact n5b93
    · exact n5b79
    · exact n5b85
    · exact n5b85
    · exact n5b92
    · exact n5b92
    · exact n5b85

set_option maxHeartbeats 2000000 in
theorem n5b96 : Node true ends5 0x1a9cdb9 := by
  apply step 1 2 4 ![(0x1a9ccb8, 0x43210), (0x18bf1f5, 0x34021), (0x1abcdef, 0x2938c), (0x12f757f, 0x28341), (0x7b3c7, 0x4389a), (0x1abcdef, 0x43012), (0x13d89b9, 0x24398), (0x12df1fd, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b94
    · exact n5b92
    · exact n5b66
    · exact n5b79
    · exact n5b95
    · exact n5b66
    · exact n5b93
    · exact n5b85

set_option maxHeartbeats 2000000 in
theorem n5b97 : Node true ends5 0x3579bdf := by
  apply step 0 2 3 ![(0x1a9cdb9, 0x4130a), (0x18bf1f5, 0x4b21), (0x12df1fd, 0x24903), (0x1aecfee, 0x2049b), (0x12df1fd, 0x34812), (0x1aecfee, 0x3148a), (0x1abcdef, 0x23498), (0x12f757f, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b96
    · exact n5b92
    · exact n5b85
    · exact n5b61
    · exact n5b85
    · exact n5b61
    · exact n5b66
    · exact n5b79

theorem n5b106 : Node true ends5 0x77704078 := by
  exact last_node (by decide +kernel)

theorem n5b98 : Node true ends5 0x51607f48 := by
  exact last_node (by decide +kernel)

theorem n5b99 : Node true ends5 0x11607f68 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b100 : Node true ends5 0x12dd53d := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x51607f48, 0x48b12), (0x3579bdf, 0x3401a), (0x3579bdf, 0x13402), (0x7f682260, 0xc8b21), (0x3579bdf, 0x40231), (0x11607f68, 0x48b12), (0x3579bdf, 0x40132)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b98
    · exact n5b97
    · exact n5b97
    · exact n5b70
    · exact n5b97
    · exact n5b99
    · exact n5b97

theorem n5b101 : Node true ends5 0xfde80128 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b102 : Node true ends5 0x12cd5fc := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x12dd53d, 0x39a4), (0x3579bdf, 0x3401a), (0x12dd53d, 0x3a94), (0x3a10fbd8, 0x9cba8), (0x3579bdf, 0x94a3), (0xfde80128, 0xc812b), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b100
    · exact n5b97
    · exact n5b100
    · exact n5b80
    · exact n5b97
    · exact n5b101
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b103 : Node true ends5 0x13cd5fc := by
  apply step 0 1 4 ![(0x3579bdf, 0x34029), (0x12dd53d, 0x39a4), (0x3579bdf, 0x3401a), (0x12dd53d, 0x3a94), (0x12cd5fc, 0x43210), (0x3579bdf, 0x493a), (0x12cd5fc, 0x43120), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b100
    · exact n5b97
    · exact n5b100
    · exact n5b102
    · exact n5b97
    · exact n5b102
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b104 : Node true ends5 0x1b4fcc := by
  apply step 0 1 3 ![(0x13cd5fc, 0x92cb0), (0x13cd5fc, 0x43812), (0x13cd5fc, 0x23904), (0x3579bdf, 0x24130), (0x3579bdf, 0x32498), (0x3579bdf, 0x32049), (0x13cd5fc, 0x83412), (0x3579bdf, 0x32401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b103
    · exact n5b103
    · exact n5b103
    · exact n5b97
    · exact n5b97
    · exact n5b97
    · exact n5b103
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b105 : Node true ends5 0x12f6767 := by
  apply step 0 2 3 ![(0x3579bdf, 0x43218), (0x1b4fcc, 0x14a3), (0x3a10fbd8, 0x1ac0b), (0x13cd5fc, 0x24893), (0x3579bdf, 0x41328), (0x3579bdf, 0x13402), (0x3579bdf, 0x32140), (0xfbd8e088, 0xb9a8c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b104
    · exact n5b80
    · exact n5b103
    · exact n5b97
    · exact n5b97
    · exact n5b97
    · exact n5b6

theorem n5b107 : Node true ends5 0x77784068 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b108 : Node true ends5 0x12ddd2d := by
  apply step 0 1 4 ![(0x3579bdf, 0x23948), (0x77704078, 0xc3a90), (0x12f6767, 0x42318), (0x12f6767, 0x34012), (0x77784068, 0xc81b2), (0x3579bdf, 0x40231), (0x77784068, 0xc3a90), (0x77782038, 0xc3a09)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b106
    · exact n5b105
    · exact n5b105
    · exact n5b107
    · exact n5b97
    · exact n5b107
    · exact n5b23

set_option maxHeartbeats 2000000 in
theorem n5b109 : Node true ends5 0x1b7c38 := by
  apply step 0 2 3 ![(0x3579bdf, 0x1482b), (0x12f6767, 0x4309a), (0x3579bdf, 0x12b48), (0x3579bdf, 0x214b0), (0x12f6767, 0x4318a), (0x12f6767, 0x24103), (0x3579bdf, 0x43281), (0x3579bdf, 0x24310)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b105
    · exact n5b97
    · exact n5b97
    · exact n5b105
    · exact n5b105
    · exact n5b97
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b110 : Node true ends5 0x1b7c7c := by
  apply step 0 1 3 ![(0x3579bdf, 0x40329), (0x12f6767, 0x4309a), (0x1b7c38, 0x43210), (0x13cd5fc, 0x4123), (0x3579bdf, 0x42318), (0x3579bdf, 0x24310), (0x3579bdf, 0x38a49), (0xfde820e8, 0xbac98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b105
    · exact n5b109
    · exact n5b103
    · exact n5b97
    · exact n5b97
    · exact n5b97
    · exact n5b48

set_option maxHeartbeats 2000000 in
theorem n5b111 : Node true ends5 0x13ddd3d := by
  apply step 0 2 3 ![(0x3579bdf, 0x1482b), (0x3579bdf, 0x104b2), (0x12ddd2d, 0x43210), (0x3579bdf, 0x42013), (0x1b7c7c, 0x349a0), (0x13cd5fc, 0x3a94), (0x3579bdf, 0x34029), (0x12f6767, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b97
    · exact n5b108
    · exact n5b97
    · exact n5b110
    · exact n5b103
    · exact n5b97
    · exact n5b105

theorem n5b112 : Node true ends5 0xe287f48 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b113 : Node true ends5 0x12c5dfc := by
  apply step 0 1 4 ![(0x13ddd3d, 0x30429), (0xe287f48, 0xc9ab), (0x13ddd3d, 0x24183), (0x13ddd3d, 0x39a4), (0x3579bdf, 0x39402), (0x3579bdf, 0x4092b), (0x3a287f40, 0xca9b), (0x3579bdf, 0x4a39)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b111
    · exact n5b112
    · exact n5b111
    · exact n5b111
    · exact n5b97
    · exact n5b97
    · exact n5b22
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b114 : Node true ends5 0x12c66ec := by
  apply step 0 2 3 ![(0x3579bdf, 0x43218), (0x12c5dfc, 0x4013a), (0x13ddd3d, 0x82b94), (0x13ddd3d, 0x249b0), (0x12c5dfc, 0x34102), (0x75703708, 0x21034), (0x12c5dfc, 0x42318), (0x3579bdf, 0x24839)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b97
    · exact n5b113
    · exact n5b111
    · exact n5b111
    · exact n5b113
    · exact n5b77
    · exact n5b113
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b115 : Node true ends5 0x12f66ee := by
  apply step 1 2 3 ![(0x12c66ec, 0x43210), (0x3579bdf, 0x43218), (0x13ddd3d, 0x24983), (0x7f682260, 0xabc89), (0x3579bdf, 0x84329), (0x12c5dfc, 0x34102), (0x3579bdf, 0x23948), (0xfaa80ce8, 0x9cab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b114
    · exact n5b97
    · exact n5b111
    · exact n5b70
    · exact n5b97
    · exact n5b113
    · exact n5b97
    · exact n5b75

theorem n5b116 : Node true ends5 0xfdc0a8e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b117 : Node true ends5 0x1f6e13 := by
  apply step 0 1 4 ![(0x12f66ee, 0x42310), (0x12f66ee, 0x201bc), (0x12f66ee, 0x210bc), (0xfdc0a8e8, 0xba98c), (0x12f66ee, 0x48239), (0x13ddd3d, 0x40392), (0x13ddd3d, 0x41382), (0x12f66ee, 0x1240b)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b115
    · exact n5b115
    · exact n5b115
    · exact n5b116
    · exact n5b115
    · exact n5b111
    · exact n5b111
    · exact n5b115

set_option maxHeartbeats 2000000 in
theorem n5b118 : Node true ends5 0x11f99bb := by
  apply step 0 2 3 ![(0x1f6e13, 0x18432), (0x3579bdf, 0x43201), (0x13ddd3d, 0x24183), (0x3579bdf, 0x41230), (0x12f66ee, 0x43209), (0x3579bdf, 0x41320), (0xfdc0a8e8, 0xcba9), (0xfbd8d840, 0xba9c0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b117
    · exact n5b97
    · exact n5b111
    · exact n5b97
    · exact n5b115
    · exact n5b97
    · exact n5b116
    · exact n5b50

set_option maxHeartbeats 2000000 in
theorem n5b122 : Node true ends5 0x13f9898 := by
  apply step 0 2 3 ![(0x13ddd3d, 0x81ac3), (0x13ddd3d, 0x90ac3), (0x12f66ee, 0x42318), (0x11f99bb, 0x42310), (0x13ddd3d, 0x34092), (0x1b10fbd8, 0x1b284), (0x3579bdf, 0x3c892), (0x12f66ee, 0x23140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b111
    · exact n5b111
    · exact n5b115
    · exact n5b118
    · exact n5b111
    · exact n5b35
    · exact n5b97
    · exact n5b115

theorem n5b119 : Node true ends5 0xfce801a8 := by
  exact last_node (by decide +kernel)

theorem n5b120 : Node true ends5 0xe48fea8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b121 : Node true ends5 0x13f9595 := by
  apply step 1 2 3 ![(0x13ddd3d, 0x3a94), (0x11f99bb, 0x41302), (0x11f99bb, 0x42301), (0xfce801a8, 0x8c9ab), (0x13ddd3d, 0x340a1), (0xf1503398, 0x49b02), (0xf1503398, 0x4ab01), (0xe48fea8, 0xacb9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b111
    · exact n5b118
    · exact n5b118
    · exact n5b119
    · exact n5b111
    · exact n5b89
    · exact n5b89
    · exact n5b120

set_option maxHeartbeats 2000000 in
theorem n5b123 : Node true ends5 0x13f9d9d := by
  apply step 0 2 4 ![(0x13f9898, 0x43210), (0x13f9595, 0x43210), (0x3579bdf, 0x923c0), (0x3579bdf, 0x2301c), (0x1b7c7c, 0x43182), (0x3579bdf, 0x43201), (0x12f66ee, 0x42318), (0x11f99bb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b122
    · exact n5b121
    · exact n5b97
    · exact n5b97
    · exact n5b110
    · exact n5b97
    · exact n5b115
    · exact n5b118

set_option maxHeartbeats 2000000 in
theorem n5b124 : Node true ends5 0x183dd50 := by
  apply step 0 2 3 ![(0x77780248, 0xc3209), (0x13f9d9d, 0x9ba4), (0x13f9d9d, 0xcb09a), (0x13f9d9d, 0x2409b), (0x13f9d9d, 0x3409a), (0x13f9d9d, 0xc0ba9), (0x13ddd3d, 0x29340), (0x13f9d9d, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b57
    · exact n5b123
    · exact n5b123
    · exact n5b123
    · exact n5b123
    · exact n5b123
    · exact n5b111
    · exact n5b123

set_option maxHeartbeats 2000000 in
theorem n5b125 : Node true ends5 0x198fbd8 := by
  apply step 1 2 4 ![(0x13ddd3d, 0x90ab4), (0x3579bdf, 0x1483a), (0x183dd50, 0x902b4), (0x13f9d9d, 0x1843a), (0x13f9d9d, 0x8a41b), (0x1b10fbd8, 0xac8b1), (0x3579bdf, 0xb489a), (0xfbd80118, 0xc3210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b111
    · exact n5b97
    · exact n5b124
    · exact n5b123
    · exact n5b123
    · exact n5b35
    · exact n5b97
    · exact n5b21

set_option maxHeartbeats 2000000 in
theorem n5b126 : Node true ends5 0x1eeacc := by
  apply step 1 2 3 ![(0x13ddd3d, 0x839a4), (0x198fbd8, 0x42031), (0x3579bdf, 0x94328), (0x198fbd8, 0x98ac3), (0x13f9d9d, 0x839a4), (0x13ddd3d, 0x3a418), (0x198fbd8, 0x9cb82), (0x13f9d9d, 0x38249)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b111
    · exact n5b125
    · exact n5b97
    · exact n5b125
    · exact n5b123
    · exact n5b111
    · exact n5b125
    · exact n5b123

set_option maxHeartbeats 2000000 in
theorem n5b127 : Node true ends5 0x1a9dcf0 := by
  apply step 1 2 3 ![(0x75703708, 0xbc09a), (0x3579bdf, 0x40a31), (0x13f9d9d, 0x90ac3), (0x13ddd3d, 0x43210), (0x1eeacc, 0x43821), (0x198fbd8, 0xacb98), (0x1a9ccb8, 0x930c2), (0x13ddd3d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b77
    · exact n5b97
    · exact n5b123
    · exact n5b111
    · exact n5b126
    · exact n5b125
    · exact n5b94
    · exact n5b111

set_option maxHeartbeats 2000000 in
theorem n5b128 : Node true ends5 0x358bbf8 := by
  apply step 1 2 4 ![(0x1a9dcf0, 0xa8cb1), (0x13ddd3d, 0x138a4), (0x3579bdf, 0x31482), (0x13f9d9d, 0x31428), (0x3579bdf, 0x4a893), (0x3579bdf, 0xa148b), (0x198fbd8, 0x42039), (0x13f9d9d, 0x1843a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b127
    · exact n5b111
    · exact n5b97
    · exact n5b123
    · exact n5b97
    · exact n5b97
    · exact n5b125
    · exact n5b123

set_option maxHeartbeats 2000000 in
theorem n5b129 : Node true ends5 0x13fc5d5 := by
  apply step 0 1 2 ![(0x13f9d9d, 0x930c2), (0x3579bdf, 0x30492), (0x358bbf8, 0x39204), (0x3579bdf, 0x40312), (0x3579bdf, 0x32940), (0xfbd0b888, 0xa8b1c), (0x13f9d9d, 0x43210), (0xfde820e8, 0x8cba9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b123
    · exact n5b97
    · exact n5b128
    · exact n5b97
    · exact n5b97
    · exact n5b1
    · exact n5b123
    · exact n5b48

set_option maxHeartbeats 2000000 in
theorem n5b130 : Node true ends5 0x1a8cdf8 := by
  apply step 1 2 4 ![(0x75703708, 0xb1248), (0x13fc5d5, 0x3a94), (0x13fc5d5, 0xb89a4), (0x13f9d9d, 0x23489), (0x3579bdf, 0x4983a), (0x13f9d9d, 0xba489), (0x13f9d9d, 0x24938), (0x358bbf8, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b77
    · exact n5b129
    · exact n5b129
    · exact n5b123
    · exact n5b97
    · exact n5b123
    · exact n5b123
    · exact n5b128

set_option maxHeartbeats 2000000 in
theorem n5b131 : Node true ends5 0x1ace5ec := by
  apply step 0 1 4 ![(0x75703708, 0x21034), (0x358bbf8, 0x98b2c), (0x13f9d9d, 0x28439), (0x13ddd3d, 0x34102), (0x3579bdf, 0x49a83), (0x13f9d9d, 0x24983), (0x1a8cdf8, 0x4821b), (0x358bbf8, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b77
    · exact n5b128
    · exact n5b123
    · exact n5b111
    · exact n5b97
    · exact n5b123
    · exact n5b130
    · exact n5b128

set_option maxHeartbeats 2000000 in
theorem n5b132 : Node true ends5 0x1b3c1f := by
  apply step 0 1 3 ![(0x1ace5ec, 0x483a9), (0x1ace5ec, 0x4318a), (0x13ddd3d, 0x201b4), (0x13fc5d5, 0x34a90), (0x13fc5d5, 0x34892), (0x1ace5ec, 0x349a8), (0x13fc5d5, 0x24103), (0x3579bdf, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b131
    · exact n5b131
    · exact n5b111
    · exact n5b129
    · exact n5b129
    · exact n5b131
    · exact n5b129
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b133 : Node true ends5 0x1b3c3f := by
  apply step 0 1 3 ![(0x1ace5ec, 0x4310a), (0x1b3c1f, 0x43210), (0x1b3c1f, 0x43128), (0x13f9d9d, 0x24013), (0x3579bdf, 0x43281), (0x13fc5d5, 0x14283), (0x13fc5d5, 0x24103), (0x3579bdf, 0x43102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b131
    · exact n5b132
    · exact n5b132
    · exact n5b123
    · exact n5b97
    · exact n5b129
    · exact n5b129
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b134 : Node true ends5 0x35abbfa := by
  apply step 1 2 3 ![(0x358bbf8, 0x43210), (0x13fc5d5, 0xa18b4), (0x1ace5ec, 0x42309), (0x3579bdf, 0x1482b), (0x1b3c3f, 0x34a89), (0x13ddd3d, 0x138a4), (0x3579bdf, 0x34128), (0x13f9d9d, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b128
    · exact n5b129
    · exact n5b131
    · exact n5b97
    · exact n5b133
    · exact n5b111
    · exact n5b97
    · exact n5b123

theorem n5b135 : Node true ends5 0xfea8c0e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b136 : Node true ends5 0x11b9bdf := by
  apply step 0 2 3 ![(0x35abbfa, 0x43210), (0x3579bdf, 0x4a103), (0x35abbfa, 0x2094b), (0x11b95bf, 0x42310), (0x35abbfa, 0x3184a), (0x3579bdf, 0x43012), (0xddc0f8a8, 0xcba9), (0xfea8c0e8, 0x98bca)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b134
    · exact n5b97
    · exact n5b134
    · exact n5b17
    · exact n5b134
    · exact n5b97
    · exact n5b4
    · exact n5b135

theorem n5b137 : Node true ends5 0x2e20fee8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b138 : Node true ends5 0x11b4bfb := by
  apply step 0 1 3 ![(0x11b9bdf, 0x24938), (0x35abbfa, 0x43128), (0xe48fea8, 0x1b8ca), (0x2e20fee8, 0x18abc), (0x11b9bdf, 0x43128), (0x35abbfa, 0x32049), (0x3579bdf, 0x34128), (0x2e20fee8, 0x1b8ac)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b136
    · exact n5b134
    · exact n5b120
    · exact n5b137
    · exact n5b136
    · exact n5b134
    · exact n5b97
    · exact n5b137

theorem n5b139 : Node true ends5 0xfee80228 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b140 : Node true ends5 0x176a7f := by
  apply step 1 2 3 ![(0x35abbfa, 0x43281), (0x11b4bfb, 0x41032), (0x11b4bfb, 0x42031), (0x11b4bfb, 0x42130), (0xfee80228, 0xb89ac), (0x2e20fee8, 0x398ac), (0x2e20fee8, 0x3a89c), (0x2e20fee8, 0x3c8a9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b134
    · exact n5b138
    · exact n5b138
    · exact n5b138
    · exact n5b139
    · exact n5b137
    · exact n5b137
    · exact n5b137

set_option maxHeartbeats 2000000 in
theorem n5b141 : Node true ends5 0x11b5bfb := by
  apply step 1 2 3 ![(0x35abbfa, 0x41382), (0x176a7f, 0x41302), (0x3579bdf, 0x43128), (0x2e20fee8, 0x1cb8a), (0x11b9bdf, 0x43128), (0x2e20fee8, 0x1b8ac), (0x11b4bfb, 0x43210), (0xfbd8d840, 0xcb9a0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b134
    · exact n5b140
    · exact n5b97
    · exact n5b137
    · exact n5b136
    · exact n5b137
    · exact n5b138
    · exact n5b50

set_option maxHeartbeats 2000000 in
theorem n5b142 : Node true ends5 0x1b7c7f := by
  apply step 0 1 3 ![(0x35abbfa, 0x4b281), (0x11b9bdf, 0x40329), (0x35abbfa, 0x40329), (0x11b5bfb, 0x40132), (0x3579bdf, 0x42318), (0x3579bdf, 0x24310), (0x11b9bdf, 0x41328), (0xfde820e8, 0xbac98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b134
    · exact n5b136
    · exact n5b134
    · exact n5b141
    · exact n5b97
    · exact n5b97
    · exact n5b136
    · exact n5b48

set_option maxHeartbeats 2000000 in
theorem n5b143 : Node true ends5 0x12f77af := by
  apply step 0 1 4 ![(0x35abbfa, 0x34120), (0x35abbfa, 0x2481b), (0x3579bdf, 0x21384), (0x3a10fbd8, 0x1ac0b), (0x3579bdf, 0x42183), (0x1b7c7f, 0x42301), (0x11b9bdf, 0x41238), (0x11b5bfb, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b134
    · exact n5b134
    · exact n5b97
    · exact n5b80
    · exact n5b97
    · exact n5b142
    · exact n5b136
    · exact n5b141

set_option maxHeartbeats 2000000 in
theorem n5b144 : Node true ends5 0x172f3f := by
  apply step 0 1 3 ![(0x12f77af, 0x2849b), (0x12f77af, 0x43021), (0x35abbfa, 0x40329), (0x12f77af, 0x43128), (0x12f77af, 0x41320), (0x12f77af, 0x43209), (0xd840fee8, 0x4ab90), (0x3579bdf, 0x3142)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b143
    · exact n5b143
    · exact n5b134
    · exact n5b143
    · exact n5b143
    · exact n5b143
    · exact n5b15
    · exact n5b97

set_option maxHeartbeats 2000000 in
theorem n5b145 : Node true ends5 0x1f3b3f := by
  apply step 0 2 3 ![(0x172f3f, 0x18432), (0x172f3f, 0x40123), (0x3579bdf, 0x12483), (0x12f77af, 0x13248), (0x12f77af, 0x42310), (0x3579bdf, 0x43102), (0x172f3f, 0x34218), (0x172f3f, 0x21340)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b144
    · exact n5b144
    · exact n5b97
    · exact n5b143
    · exact n5b143
    · exact n5b97
    · exact n5b144
    · exact n5b144

set_option maxHeartbeats 2000000 in
theorem n5b146 : Node true ends5 0x35bbbfb := by
  apply step 0 2 3 ![(0x35abbfa, 0x43210), (0x1b10fbd8, 0x49203), (0x1f3b3f, 0x42183), (0x35abbfa, 0x1384a), (0x12f77af, 0x3841a), (0x3579bdf, 0x3410a), (0x3579bdf, 0x34128), (0x12f77af, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b134
    · exact n5b35
    · exact n5b145
    · exact n5b134
    · exact n5b143
    · exact n5b97
    · exact n5b97
    · exact n5b143

set_option maxHeartbeats 2000000 in
theorem n5b147 : Node true ends5 0x13f8bbb := by
  apply step 0 2 4 ![(0xfde820e8, 0xcba9), (0x35bbbfb, 0x14238), (0xfbd0b888, 0x9bac0), (0x35bbbfb, 0x12c38), (0x35bbbfb, 0x34982), (0xfde820e8, 0xc0ba9), (0xfbd8e088, 0xa9b0c), (0xfdc0a8e8, 0xcba9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b48
    · exact n5b146
    · exact n5b1
    · exact n5b146
    · exact n5b146
    · exact n5b48
    · exact n5b6
    · exact n5b116

set_option maxHeartbeats 2000000 in
theorem n5b148 : Node true ends5 0x12fc1e5 := by
  apply step 0 1 4 ![(0x35bbbfb, 0x32490), (0x35bbbfb, 0x23498), (0x13f8bbb, 0x43210), (0x13f8bbb, 0x312c), (0x35bbbfb, 0x3418a), (0x13f8bbb, 0x24398), (0x35bbbfb, 0x134a8), (0x13f8bbb, 0xa031c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b146
    · exact n5b147
    · exact n5b147
    · exact n5b146
    · exact n5b147
    · exact n5b146
    · exact n5b147

set_option maxHeartbeats 2000000 in
theorem n5b149 : Node true ends5 0x1b74fc := by
  apply step 0 1 2 ![(0x35bbbfb, 0x341a0), (0x13f8bbb, 0x43092), (0x13f8bbb, 0x43182), (0x13f8bbb, 0x140ab), (0x13f8bbb, 0x2489b), (0x35bbbfb, 0x3492), (0x35bbbfb, 0x3401a), (0x35bbbfb, 0x3490a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b147
    · exact n5b147
    · exact n5b147
    · exact n5b147
    · exact n5b146
    · exact n5b146
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b150 : Node true ends5 0x1abcbfb := by
  apply step 0 2 3 ![(0x35bbbfb, 0x41382), (0x12fc1e5, 0x14a83), (0x35bbbfb, 0x24389), (0x1b74fc, 0x24903), (0x35bbbfb, 0x8413a), (0x35bbbfb, 0x41832), (0x13f8bbb, 0x23489), (0x35bbbfb, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b148
    · exact n5b146
    · exact n5b149
    · exact n5b146
    · exact n5b146
    · exact n5b147
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b151 : Node true ends5 0x12fc1aa := by
  apply step 0 1 4 ![(0x1abcbfb, 0x93c20), (0x1abcbfb, 0x3094a), (0x1abcbfb, 0x23489), (0x1abcbfb, 0x3104a), (0x1abcbfb, 0x48239), (0x1abcbfb, 0x43021), (0x1abcbfb, 0x43210), (0x35bbbfb, 0x23948)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b152 : Node true ends5 0x17bc1c := by
  apply step 0 1 3 ![(0x1abcbfb, 0x40231), (0x1abcbfb, 0xa903c), (0x1abcbfb, 0x148ba), (0x1abcbfb, 0x214b8), (0x12fc1aa, 0x42301), (0x1abcbfb, 0x4301a), (0x35bbbfb, 0x14328), (0x1abcbfb, 0x341a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b151
    · exact n5b150
    · exact n5b146
    · exact n5b150

set_option maxHeartbeats 2000000 in
theorem n5b153 : Node true ends5 0x13fd51d := by
  apply step 0 1 2 ![(0x17bc1c, 0x349a0), (0x12cd5fc, 0x39a4), (0x12fc1aa, 0x41328), (0x1abcbfb, 0x10b4a), (0x1abcbfb, 0x92c38), (0x35bbbfb, 0x4329), (0x35bbbfb, 0x24138), (0x35bbbfb, 0x23401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b152
    · exact n5b102
    · exact n5b151
    · exact n5b150
    · exact n5b150
    · exact n5b146
    · exact n5b146
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b154 : Node true ends5 0x11bc5aa := by
  apply step 0 1 2 ![(0x13fd51d, 0x39428), (0x35bbbfb, 0x43201), (0x13fd51d, 0x41238), (0x13fd51d, 0x148b2), (0x35bbbfb, 0x32940), (0x1abcbfb, 0x349a), (0x35bbbfb, 0x42310), (0x1abcbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b153
    · exact n5b146
    · exact n5b153
    · exact n5b153
    · exact n5b146
    · exact n5b150
    · exact n5b146
    · exact n5b150

set_option maxHeartbeats 2000000 in
theorem n5b155 : Node true ends5 0x12fdd1d := by
  apply step 0 1 2 ![(0x13fd51d, 0x34092), (0x35bbbfb, 0x43201), (0x11bc5aa, 0x41238), (0x13fd51d, 0x43120), (0x1abcbfb, 0x92c38), (0x35bbbfb, 0x4329), (0x12c5dfc, 0x24183), (0x35bbbfb, 0x23401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b153
    · exact n5b146
    · exact n5b154
    · exact n5b153
    · exact n5b150
    · exact n5b146
    · exact n5b113
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b156 : Node true ends5 0x1a8ddf8 := by
  apply step 1 2 4 ![(0x35bbbfb, 0xab98c), (0x12fdd1d, 0x3a94), (0x12fdd1d, 0xb89a4), (0x12fdd1d, 0x30429), (0x35bbbfb, 0xa8b49), (0x1abcbfb, 0xa4b01), (0x1abcbfb, 0x940b2), (0x35bbbfb, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b155
    · exact n5b155
    · exact n5b155
    · exact n5b146
    · exact n5b150
    · exact n5b150
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b157 : Node true ends5 0x183dcd0 := by
  apply step 0 2 3 ![(0x35bbbfb, 0xacb98), (0x1a8ddf8, 0x4183a), (0x13fd51d, 0xc9ab0), (0x1a8ddf8, 0x4231), (0x1a8ddf8, 0xacb89), (0x35bbbfb, 0xc9a3), (0x12fdd1d, 0x9c03a), (0x35bbbfb, 0x30294)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b156
    · exact n5b153
    · exact n5b156
    · exact n5b156
    · exact n5b146
    · exact n5b155
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b158 : Node true ends5 0x1acddac := by
  apply step 0 1 4 ![(0x12fdd1d, 0x829b4), (0x1a8ddf8, 0x90ac3), (0x183dcd0, 0x821b4), (0x12fdd1d, 0x30429), (0x1abcbfb, 0x4938a), (0x35bbbfb, 0x40392), (0x12fdd1d, 0x8b429), (0x1a8ddf8, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b155
    · exact n5b156
    · exact n5b157
    · exact n5b155
    · exact n5b150
    · exact n5b146
    · exact n5b155
    · exact n5b156

set_option maxHeartbeats 2000000 in
theorem n5b159 : Node true ends5 0x1acddfc := by
  apply step 0 2 3 ![(0x1a8ddf8, 0x43210), (0x35bbbfb, 0xa094b), (0x1acddac, 0x43210), (0x1abcbfb, 0x4293), (0x1abcbfb, 0x39a40), (0x13fd51d, 0x39a4), (0x1abcbfb, 0x34201), (0x12fdd1d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b156
    · exact n5b146
    · exact n5b158
    · exact n5b150
    · exact n5b150
    · exact n5b153
    · exact n5b150
    · exact n5b155

set_option maxHeartbeats 2000000 in
theorem n5b160 : Node true ends5 0x12fc5e5 := by
  apply step 0 1 4 ![(0x35bbbfb, 0x32490), (0x1abcbfb, 0x3094a), (0x1acddfc, 0x32498), (0x1abcbfb, 0x32409), (0x1abcbfb, 0x39402), (0x1abcbfb, 0x43021), (0x35bbbfb, 0x32940), (0x35bbbfb, 0x23948)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b150
    · exact n5b159
    · exact n5b150
    · exact n5b150
    · exact n5b150
    · exact n5b146
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b161 : Node true ends5 0x13fc5f5 := by
  apply step 0 1 2 ![(0x7b3c7, 0x394a0), (0x12dd1fd, 0x3a94), (0x1abcbfb, 0x30a49), (0x35bbbfb, 0x413a), (0x12fc5e5, 0x43210), (0x1abcbfb, 0x3094a), (0x35bbbfb, 0x24138), (0x35bbbfb, 0x3a1c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b95
    · exact n5b81
    · exact n5b150
    · exact n5b146
    · exact n5b160
    · exact n5b150
    · exact n5b146
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b162 : Node true ends5 0x11bc5bb := by
  apply step 0 1 2 ![(0x13fc5f5, 0x34298), (0x13fc5f5, 0x39a4), (0x35bbbfb, 0x13a48), (0x35bbbfb, 0x413a), (0x13fc5f5, 0x24893), (0xfde820e8, 0xc1b8a), (0x35bbbfb, 0x42310), (0x1abcbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b161
    · exact n5b161
    · exact n5b146
    · exact n5b146
    · exact n5b161
    · exact n5b48
    · exact n5b146
    · exact n5b150

set_option maxHeartbeats 2000000 in
theorem n5b163 : Node true ends5 0x11bcbfb := by
  apply step 0 2 3 ![(0x35bbbfb, 0x41382), (0x13fc5f5, 0x14a83), (0x1abcbfb, 0x43210), (0x11bc5bb, 0x42310), (0x35bbbfb, 0x8413a), (0x35bbbfb, 0x13a48), (0x35bbbfb, 0x43210), (0x11b4bfb, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b161
    · exact n5b150
    · exact n5b162
    · exact n5b146
    · exact n5b146
    · exact n5b146
    · exact n5b138

set_option maxHeartbeats 2000000 in
theorem n5b164 : Node true ends5 0x1fbb3b := by
  apply step 0 2 3 ![(0x13fc5f5, 0x18b24), (0x11bcbfb, 0x41302), (0x11bcbfb, 0x2184b), (0x13fc5f5, 0x42031), (0x35bbbfb, 0x41230), (0x13fc5f5, 0x43021), (0x1abcbfb, 0x2184b), (0x11bcbfb, 0x23410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b161
    · exact n5b163
    · exact n5b163
    · exact n5b161
    · exact n5b146
    · exact n5b161
    · exact n5b150
    · exact n5b163

set_option maxHeartbeats 2000000 in
theorem n5b165 : Node true ends5 0x1adddfd := by
  apply step 1 2 3 ![(0x1acddfc, 0x43210), (0x35bbbfb, 0xa410b), (0x1fbb3b, 0x9024b), (0x35bbbfb, 0x43201), (0x35bbbfb, 0x43298), (0x13fc5f5, 0x3a94), (0x1abcbfb, 0x34201), (0x11bcbfb, 0x34201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b159
    · exact n5b146
    · exact n5b164
    · exact n5b146
    · exact n5b146
    · exact n5b161
    · exact n5b150
    · exact n5b163

theorem n5b167 : Node true ends5 0xcac8fb50 := by
  exact last_node (by decide +kernel)

theorem n5b166 : Node true ends5 0xfbd08ac8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b168 : Node true ends5 0x18fb3af := by
  apply step 0 1 4 ![(0x1adddfd, 0x829b4), (0xcac8fb50, 0x9bc8a), (0xfbd08ac8, 0xbc9a), (0x1adddfd, 0x130a4), (0x1adddfd, 0x84293), (0xcac8fb50, 0x8cba9), (0x35bbbfb, 0x1438a), (0x1adddfd, 0x14302)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b165
    · exact n5b167
    · exact n5b166
    · exact n5b165
    · exact n5b165
    · exact n5b167
    · exact n5b146
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b169 : Node true ends5 0x18bd5df := by
  apply step 1 2 3 ![(0x18fb3af, 0x3049a), (0x18fb3af, 0x413a8), (0x18fb3af, 0x42398), (0x1adddfd, 0x24183), (0x35bbbfb, 0x3904a), (0x35bbbfb, 0x31a40), (0x35bbbfb, 0x32940), (0x35bbbfb, 0x23049)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b168
    · exact n5b168
    · exact n5b168
    · exact n5b165
    · exact n5b146
    · exact n5b146
    · exact n5b146
    · exact n5b146

theorem n5b170 : Node true ends5 0xfdc8e0a8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b171 : Node true ends5 0x12f7737 := by
  apply step 0 2 3 ![(0x18bd5df, 0x120b4), (0x1adddfd, 0x1ac3), (0x18bd5df, 0x214b0), (0xfde8c0a8, 0xab98c), (0x18fb3af, 0x24138), (0x18fb3af, 0x1204b), (0x35bbbfb, 0x23418), (0xfdc8e0a8, 0x8c9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b169
    · exact n5b165
    · exact n5b169
    · exact n5b10
    · exact n5b168
    · exact n5b168
    · exact n5b146
    · exact n5b170

set_option maxHeartbeats 2000000 in
theorem n5b172 : Node true ends5 0x17af3f := by
  apply step 0 1 3 ![(0x12f7737, 0x43128), (0x18bd5df, 0x401ab), (0x1adddfd, 0x42301), (0x18bd5df, 0x14203), (0x18fb3af, 0x41320), (0x1adddfd, 0x340a1), (0x12f7737, 0x38421), (0x12f7737, 0x40321)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b171
    · exact n5b169
    · exact n5b165
    · exact n5b169
    · exact n5b168
    · exact n5b165
    · exact n5b171
    · exact n5b171

set_option maxHeartbeats 2000000 in
theorem n5b173 : Node true ends5 0x18fb3bf := by
  apply step 0 2 3 ![(0x12f7737, 0x18342), (0x18bd5df, 0x43021), (0x18fb3af, 0x43210), (0x1adddfd, 0x24093), (0x35bbbfb, 0x3814a), (0x18bd5df, 0x34102), (0x12f7737, 0x28431), (0x17af3f, 0x31240)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b171
    · exact n5b169
    · exact n5b168
    · exact n5b165
    · exact n5b146
    · exact n5b169
    · exact n5b171
    · exact n5b172

set_option maxHeartbeats 2000000 in
theorem n5b174 : Node true ends5 0x187b1f7 := by
  apply step 0 1 4 ![(0x1adddfd, 0x38c12), (0x18fb3bf, 0x394a), (0x18fb3bf, 0x1384a), (0x1adddfd, 0x130c2), (0x1adddfd, 0x43821), (0x18fb3bf, 0x43012), (0x35bbbfb, 0x31a40), (0xfde820e8, 0xc2b98)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b165
    · exact n5b173
    · exact n5b173
    · exact n5b165
    · exact n5b165
    · exact n5b173
    · exact n5b146
    · exact n5b48

theorem n5b175 : Node true ends5 0xd810fbd8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b176 : Node true ends5 0x13f8eae := by
  apply step 0 1 3 ![(0x1adddfd, 0x82bc1), (0x187b1f7, 0x32489), (0x187b1f7, 0x82c31), (0x1adddfd, 0x218b4), (0x18fb3bf, 0x38429), (0x18fb3bf, 0x32984), (0xd810fbd8, 0x3a094), (0x1adddfd, 0x32148)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b165
    · exact n5b174
    · exact n5b174
    · exact n5b165
    · exact n5b173
    · exact n5b173
    · exact n5b175
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b177 : Node true ends5 0x187b3f7 := by
  apply step 0 2 3 ![(0x13f8eae, 0xa18bc), (0x18fb3bf, 0x403a9), (0x18fb3bf, 0x43210), (0x13f8eae, 0x240b9), (0x1adddfd, 0x4389a), (0x187b1f7, 0x43210), (0x13f8eae, 0x24389), (0x1adddfd, 0x130c2)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b176
    · exact n5b173
    · exact n5b173
    · exact n5b176
    · exact n5b165
    · exact n5b174
    · exact n5b176
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b178 : Node true ends5 0x18fb3ff := by
  apply step 0 1 2 ![(0x18fb3bf, 0x34a90), (0x35bbbfb, 0x30a41), (0x1adddfd, 0x43201), (0x187b3f7, 0x43210), (0x1adddfd, 0x34102), (0x187b3f7, 0x34120), (0x18fb3bf, 0x43210), (0x35bbbfb, 0x40239)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b173
    · exact n5b146
    · exact n5b165
    · exact n5b177
    · exact n5b165
    · exact n5b177
    · exact n5b173
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b179 : Node true ends5 0x1acf5ec := by
  apply step 0 1 4 ![(0x1adddfd, 0x9acb0), (0x1adddfd, 0x90ac3), (0x18fb3ff, 0x8123c), (0x1adddfd, 0xa09c3), (0x18fb3ff, 0x493a8), (0x18fb3ff, 0x492b0), (0x1a8ddf8, 0x43120), (0x1adddfd, 0x4031a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b165
    · exact n5b165
    · exact n5b178
    · exact n5b165
    · exact n5b178
    · exact n5b178
    · exact n5b156
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b180 : Node true ends5 0x12fdd8d := by
  apply step 1 2 3 ![(0x1acf5ec, 0x42318), (0x18fb3ff, 0x412b0), (0x18fb3ff, 0x24938), (0x1adddfd, 0x24183), (0x1adddfd, 0x24813), (0x1adddfd, 0x39a4), (0x35bbbfb, 0x23498), (0x1adddfd, 0x23410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b179
    · exact n5b178
    · exact n5b178
    · exact n5b165
    · exact n5b165
    · exact n5b165
    · exact n5b146
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b181 : Node true ends5 0x18bd8fa := by
  apply step 1 2 3 ![(0x1acf5ec, 0x43120), (0x1adddfd, 0xa18b4), (0x18fb3ff, 0x42398), (0x12fdd8d, 0x41328), (0x18fb3ff, 0x3a489), (0x1acf5ec, 0x3a0c1), (0x1adddfd, 0x34201), (0x1adddfd, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b179
    · exact n5b165
    · exact n5b178
    · exact n5b180
    · exact n5b178
    · exact n5b179
    · exact n5b165
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b182 : Node true ends5 0x1acf5fc := by
  apply step 0 1 3 ![(0x1acf5ec, 0x43210), (0x35bbbfb, 0x40392), (0x12fdd8d, 0x8b41a), (0x18fb3ff, 0x1a4b), (0x18fb3ff, 0x93a48), (0x13fd51d, 0x39a4), (0x18bd8fa, 0x34102), (0x12fdd8d, 0x3041a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b179
    · exact n5b146
    · exact n5b180
    · exact n5b178
    · exact n5b178
    · exact n5b153
    · exact n5b181
    · exact n5b180

set_option maxHeartbeats 2000000 in
theorem n5b183 : Node true ends5 0x183ddd0 := by
  apply step 0 2 3 ![(0x77780248, 0xc2390), (0x1acf5fc, 0x42839), (0x1acf5fc, 0x42398), (0x1acf5fc, 0x4231), (0x1acf5fc, 0x34021), (0x18fb3ff, 0xa31c), (0x18fb3ff, 0x34210), (0x1acf5fc, 0x3924)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b57
    · exact n5b182
    · exact n5b182
    · exact n5b182
    · exact n5b182
    · exact n5b178
    · exact n5b178
    · exact n5b182

set_option maxHeartbeats 2000000 in
theorem n5b184 : Node true ends5 0x1acfdac := by
  apply step 0 1 4 ![(0x1acf5fc, 0x98cb2), (0x1acf5fc, 0x90ca3), (0x183ddd0, 0x821b4), (0x1acf5fc, 0x43210), (0x18fb3ff, 0x493a8), (0x18fb3ff, 0x492b0), (0x1acf5fc, 0x4812b), (0x1acf5fc, 0x42318)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b182
    · exact n5b182
    · exact n5b183
    · exact n5b182
    · exact n5b178
    · exact n5b178
    · exact n5b182
    · exact n5b182

theorem n5b185 : Node true ends5 0xe8e801e8 := by
  exact last_node (by decide +kernel)

theorem n5b187 : Node true ends5 0xe2c0fea8 := by
  exact last_node (by decide +kernel)

theorem n5b186 : Node true ends5 0x77786008 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b188 : Node true ends5 0x1a8a9fc := by
  apply step 1 2 4 ![(0xe8e801e8, 0x1a0bc), (0x1acf5fc, 0xabc98), (0x1acf5fc, 0x9bca8), (0xe2c0fea8, 0x4ab09), (0x18fb3ff, 0x4a398), (0x1adddfd, 0x34120), (0x1adddfd, 0x34210), (0x77786008, 0xc0b9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b185
    · exact n5b182
    · exact n5b182
    · exact n5b187
    · exact n5b178
    · exact n5b165
    · exact n5b165
    · exact n5b186

theorem n5b189 : Node true ends5 0x7f486028 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b190 : Node true ends5 0x12c7770 := by
  apply step 0 2 3 ![(0x1acfdac, 0xba89c), (0x1acf5fc, 0x41230), (0x1acf5fc, 0x42318), (0x1a8a9fc, 0x4239), (0x1acfdac, 0x34892), (0x1acf5fc, 0x43210), (0x35bbbfb, 0x1302c), (0x7f486028, 0x8c9ab)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b184
    · exact n5b182
    · exact n5b182
    · exact n5b188
    · exact n5b184
    · exact n5b182
    · exact n5b146
    · exact n5b189

set_option maxHeartbeats 2000000 in
theorem n5b191 : Node true ends5 0x1a9acfc := by
  apply step 0 1 3 ![(0x1acf5fc, 0x4812b), (0x1adddfd, 0x34210), (0x12c7770, 0x82143), (0x1acf5fc, 0x34210), (0x18fb3ff, 0x394a8), (0x1adddfd, 0x43210), (0x1a8a9fc, 0x34210), (0x1adddfd, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b182
    · exact n5b165
    · exact n5b190
    · exact n5b182
    · exact n5b178
    · exact n5b165
    · exact n5b188
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b192 : Node true ends5 0x1acadfc := by
  apply step 0 1 3 ![(0x35bbbfb, 0x42381), (0x1adddfd, 0x940b2), (0x1acfdac, 0x43120), (0x1adddfd, 0x41230), (0x18fb3ff, 0x94a38), (0x1adddfd, 0x43210), (0x1a9acfc, 0x34210), (0x1acf5fc, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b146
    · exact n5b165
    · exact n5b184
    · exact n5b165
    · exact n5b178
    · exact n5b165
    · exact n5b191
    · exact n5b182

set_option maxHeartbeats 2000000 in
theorem n5b193 : Node true ends5 0x1acfdfc := by
  apply step 0 2 3 ![(0x1acf5fc, 0x4821b), (0x35bbbfb, 0xa094b), (0x1acfdac, 0x43210), (0x18fb3ff, 0x40293), (0x18fb3ff, 0x493a8), (0x1acf5fc, 0x43210), (0x1acadfc, 0x43210), (0x12fdd1d, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b182
    · exact n5b146
    · exact n5b184
    · exact n5b178
    · exact n5b178
    · exact n5b182
    · exact n5b192
    · exact n5b155

set_option maxHeartbeats 2000000 in
theorem n5b194 : Node true ends5 0x1a9fca8 := by
  apply step 1 2 3 ![(0x1acfdfc, 0x4821b), (0x1adddfd, 0xa09b4), (0x1adddfd, 0x90ab4), (0x7f684068, 0xc3a90), (0x1acfdfc, 0x84213), (0x1adddfd, 0xac938), (0x1adddfd, 0x9ca38), (0x7f684068, 0xba9c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b193
    · exact n5b165
    · exact n5b165
    · exact n5b44
    · exact n5b193
    · exact n5b165
    · exact n5b165
    · exact n5b44

set_option maxHeartbeats 2000000 in
theorem n5b195 : Node true ends5 0x1adfcac := by
  apply step 0 1 3 ![(0x1acfdfc, 0x43210), (0x1adddfd, 0x9bc02), (0x1a9fca8, 0x43210), (0x1adddfd, 0x41032), (0x18fb3ff, 0x3948a), (0x1adddfd, 0x43210), (0x1acfdfc, 0x34120), (0x1adddfd, 0x3041a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b193
    · exact n5b165
    · exact n5b194
    · exact n5b165
    · exact n5b178
    · exact n5b165
    · exact n5b193
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b196 : Node true ends5 0x13cabac := by
  apply step 0 1 4 ![(0x7f684068, 0xcba9), (0x1adfcac, 0x34210), (0x7f684068, 0xca9b), (0x1adddfd, 0x21cb0), (0x1adfcac, 0x43a01), (0x7f684068, 0xc0ab9), (0x7f486028, 0xc0ba9), (0x7f684068, 0xc0b9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b44
    · exact n5b195
    · exact n5b44
    · exact n5b165
    · exact n5b195
    · exact n5b44
    · exact n5b189
    · exact n5b44

set_option maxHeartbeats 2000000 in
theorem n5b197 : Node true ends5 0x13cafac := by
  apply step 0 1 3 ![(0x1adfcac, 0x82bc1), (0x1adfcac, 0x2831c), (0x1acfdfc, 0x41328), (0x1adfcac, 0x14230), (0x1adfcac, 0x43a01), (0x1adfcac, 0x34210), (0x13cabac, 0x43210), (0x35bbbfb, 0x31420)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b195
    · exact n5b195
    · exact n5b193
    · exact n5b195
    · exact n5b195
    · exact n5b195
    · exact n5b196
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b198 : Node true ends5 0x183ddd1 := by
  apply step 0 2 3 ![(0x1adfcac, 0xab18c), (0x1adfcac, 0x9ac3), (0x1adfcac, 0x24938), (0x1adfcac, 0x42183), (0x13cafac, 0x43928), (0x18fb3ff, 0x413a8), (0x18fb3ff, 0x34210), (0x13cafac, 0x923c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b195
    · exact n5b195
    · exact n5b195
    · exact n5b195
    · exact n5b197
    · exact n5b178
    · exact n5b178
    · exact n5b197

set_option maxHeartbeats 2000000 in
theorem n5b199 : Node true ends5 0x1afbcac := by
  apply step 1 2 3 ![(0x1adfcac, 0x43210), (0x13cafac, 0x8142b), (0x1adfcac, 0x2841b), (0x35bbbfb, 0x2184b), (0x1adfcac, 0x34a01), (0x183ddd1, 0x314a8), (0x1adfcac, 0x82cb1), (0x13cafac, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b195
    · exact n5b197
    · exact n5b195
    · exact n5b146
    · exact n5b195
    · exact n5b198
    · exact n5b195
    · exact n5b197

set_option maxHeartbeats 2000000 in
theorem n5b200 : Node true ends5 0x18bf5c5 := by
  apply step 0 1 3 ![(0x183ddd0, 0x42839), (0x1adfcac, 0xa9c3), (0x35bbbfb, 0x28b49), (0x1afbcac, 0x14a38), (0x1afbcac, 0x43281), (0x18fb3ff, 0x42398), (0x18fb3ff, 0x34120), (0x1acfdfc, 0x3a14)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b183
    · exact n5b195
    · exact n5b146
    · exact n5b199
    · exact n5b199
    · exact n5b178
    · exact n5b178
    · exact n5b193

set_option maxHeartbeats 2000000 in
theorem n5b201 : Node true ends5 0x359e248 := by
  apply step 1 2 4 ![(0x1adfcac, 0xc9a8b), (0x18bf5c5, 0xcba90), (0x18bf5c5, 0x92c03), (0x18bf5c5, 0x83c12), (0x18bf5c5, 0x384a9), (0x18bf5c5, 0x4103a), (0x18bf5c5, 0x294b8), (0x1adfcac, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b195
    · exact n5b200
    · exact n5b200
    · exact n5b200
    · exact n5b200
    · exact n5b200
    · exact n5b200
    · exact n5b195

set_option maxHeartbeats 2000000 in
theorem n5b202 : Node true ends5 0x359f258 := by
  apply step 0 1 4 ![(0x359e248, 0x43210), (0x1adfcac, 0x90cb2), (0x1acfdfc, 0x138a4), (0x1adfcac, 0x1a38c), (0x1afbcac, 0x8a31c), (0x1adfcac, 0x43021), (0x1adfcac, 0x14832), (0x18bf5c5, 0x4103a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b201
    · exact n5b195
    · exact n5b193
    · exact n5b195
    · exact n5b199
    · exact n5b195
    · exact n5b195
    · exact n5b200

set_option maxHeartbeats 2000000 in
theorem n5b203 : Node true ends5 0x359f3c8 := by
  apply step 0 2 3 ![(0x1adfcac, 0xb9ac0), (0x18bf5c5, 0x4012b), (0x18bf5c5, 0x184ab), (0x359f258, 0x42301), (0x1afbcac, 0x8a31c), (0x1adfcac, 0x4923), (0x35bbbfb, 0x1384a), (0x35bbbfb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b195
    · exact n5b200
    · exact n5b200
    · exact n5b202
    · exact n5b199
    · exact n5b195
    · exact n5b146
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b204 : Node true ends5 0x35ad9d8 := by
  apply step 0 3 4 ![(0x359f3c8, 0x9c0b2), (0x359f3c8, 0xab8c1), (0x1adfcac, 0xa8cb1), (0x18bf5c5, 0x3104a), (0x18bf5c5, 0x42839), (0x1adfcac, 0x90bc2), (0x1afbcac, 0x43812), (0x1afbcac, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b203
    · exact n5b203
    · exact n5b195
    · exact n5b200
    · exact n5b200
    · exact n5b195
    · exact n5b199
    · exact n5b199

set_option maxHeartbeats 2000000 in
theorem n5b205 : Node true ends5 0x3d9fad8 := by
  apply step 0 2 3 ![(0x1adfcac, 0xa8bc1), (0x18bf5c5, 0xa1b84), (0x35ad9d8, 0x8ac1b), (0x359f3c8, 0x42301), (0x1afbcac, 0x34812), (0x1adfcac, 0x43021), (0x35bbbfb, 0x31482), (0x35ad9d8, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b195
    · exact n5b200
    · exact n5b204
    · exact n5b203
    · exact n5b199
    · exact n5b195
    · exact n5b146
    · exact n5b204

set_option maxHeartbeats 2000000 in
theorem n5b206 : Node true ends5 0x183ddd3 := by
  apply step 0 2 3 ![(0x77780248, 0xc2390), (0x3d9fad8, 0x9c3a), (0x1acfdfc, 0x42398), (0x18fb3ff, 0x42103), (0x1adddfd, 0x34812), (0x18fb3ff, 0x413a8), (0x18fb3ff, 0x34210), (0x1adddfd, 0x14a83)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b57
    · exact n5b205
    · exact n5b193
    · exact n5b178
    · exact n5b165
    · exact n5b178
    · exact n5b178
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b207 : Node true ends5 0x18bf5cf := by
  apply step 0 1 2 ![(0x183ddd3, 0x42839), (0x1adddfd, 0x43120), (0x35bbbfb, 0x31a40), (0x183ddd3, 0x43120), (0x1adddfd, 0x34012), (0x18fb3ff, 0x42398), (0x18fb3ff, 0x24839), (0x1adddfd, 0x24983)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b206
    · exact n5b165
    · exact n5b146
    · exact n5b206
    · exact n5b165
    · exact n5b178
    · exact n5b178
    · exact n5b165

set_option maxHeartbeats 2000000 in
theorem n5b208 : Node true ends5 0x3dddfdd := by
  apply step 0 2 4 ![(0x3d9fad8, 0x34128), (0x1acfdfc, 0x9cb2), (0x18bf5cf, 0x293c0), (0x1adddfd, 0x29c3), (0x1acfdfc, 0x43812), (0x18fb3ff, 0x4039a), (0x1adddfd, 0x42389), (0x35bbbfb, 0x42301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b205
    · exact n5b193
    · exact n5b207
    · exact n5b165
    · exact n5b193
    · exact n5b178
    · exact n5b165
    · exact n5b146

set_option maxHeartbeats 2000000 in
theorem n5b209 : Node true ends5 0x11f7377 := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x3dddfdd, 0xa1b4), (0x3dddfdd, 0x24390), (0x3dddfdd, 0x134a0), (0x3dddfdd, 0x34290), (0xfde8c0a8, 0xba98c), (0xe2c0fea8, 0xb9ca), (0xac20fee8, 0x1bca8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b208
    · exact n5b208
    · exact n5b208
    · exact n5b208
    · exact n5b10
    · exact n5b187
    · exact n5b34

theorem n5b210 : Node true ends5 0xfde8a0c8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b211 : Node true ends5 0x17abbf := by
  apply step 1 2 3 ![(0x3dddfdd, 0x83429), (0x11f7377, 0x81342), (0x11f7377, 0x82341), (0x11f7377, 0x34821), (0x3dddfdd, 0x382c1), (0xfde8a0c8, 0xc09ba), (0xfde8a0c8, 0xc0ab9), (0xd840fee8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b209
    · exact n5b209
    · exact n5b209
    · exact n5b208
    · exact n5b210
    · exact n5b210
    · exact n5b15

set_option maxHeartbeats 2000000 in
theorem n5b212 : Node true ends5 0x172fbf := by
  apply step 0 1 3 ![(0x11f7377, 0x43928), (0x3dddfdd, 0x403a1), (0xfde8a0c8, 0x9bca0), (0x11f7377, 0x43021), (0x3dddfdd, 0x41203), (0x11f7377, 0x40132), (0x17abbf, 0x43210), (0xfde8a0c8, 0xa8bc9)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b209
    · exact n5b208
    · exact n5b210
    · exact n5b209
    · exact n5b208
    · exact n5b209
    · exact n5b211
    · exact n5b210

set_option maxHeartbeats 2000000 in
theorem n5b213 : Node true ends5 0x12f773f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x1240b), (0x3dddfdd, 0x4218b), (0x3dddfdd, 0x13402), (0x17abbf, 0x2410b), (0x3dddfdd, 0x124b8), (0x12f753f, 0x43210), (0x172fbf, 0x21348), (0x11f7377, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b208
    · exact n5b208
    · exact n5b211
    · exact n5b208
    · exact n5b71
    · exact n5b212
    · exact n5b209

set_option maxHeartbeats 2000000 in
theorem n5b214 : Node true ends5 0x1faebf := by
  apply step 0 1 4 ![(0x12f773f, 0x34821), (0x12f773f, 0x39420), (0x12f773f, 0x38421), (0x12f773f, 0x24103), (0x12f773f, 0x83249), (0x3dddfdd, 0x28314), (0x12f773f, 0x41382), (0x3dddfdd, 0x41203)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b213
    · exact n5b213
    · exact n5b213
    · exact n5b213
    · exact n5b213
    · exact n5b208
    · exact n5b213
    · exact n5b208

set_option maxHeartbeats 2000000 in
theorem n5b215 : Node true ends5 0x18fbbbf := by
  apply step 0 2 3 ![(0x3dddfdd, 0x813c2), (0x183ddd3, 0x43201), (0x18fb3bf, 0x42389), (0x1faebf, 0x2418b), (0x1faebf, 0x3481a), (0x18bd5df, 0x34102), (0x12f773f, 0x28431), (0x12f773f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b206
    · exact n5b173
    · exact n5b214
    · exact n5b214
    · exact n5b169
    · exact n5b213
    · exact n5b213

set_option maxHeartbeats 2000000 in
theorem n5b216 : Node true ends5 0x11babbf := by
  apply step 1 2 3 ![(0x7f684068, 0xc0ba9), (0x18fbbbf, 0x1483a), (0x18fbbbf, 0x24839), (0xfde8a0c8, 0xc0a9b), (0x18fbbbf, 0x34829), (0xfde8a0c8, 0xc0b9a), (0x18fbbbf, 0x34210), (0xd840fee8, 0x4b9a0)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b44
    · exact n5b215
    · exact n5b215
    · exact n5b210
    · exact n5b215
    · exact n5b210
    · exact n5b215
    · exact n5b15

theorem n5b217 : Node true ends5 0x5e48eca0 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b218 : Node true ends5 0x11b577f := by
  apply step 1 2 3 ![(0x5e48eca0, 0x9cb8a), (0x18fbbbf, 0x1403a), (0x11babbf, 0x42138), (0x18fbbbf, 0x14238), (0x11babbf, 0x43128), (0x18fbbbf, 0x14328), (0xe2c0fea8, 0x1bc8a), (0xfee8e088, 0xc89ba)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b217
    · exact n5b215
    · exact n5b216
    · exact n5b215
    · exact n5b216
    · exact n5b215
    · exact n5b187
    · exact n5b31

set_option maxHeartbeats 2000000 in
theorem n5b219 : Node true ends5 0x1b2fbf := by
  apply step 0 1 3 ![(0x11b577f, 0x48132), (0x5e48eca0, 0xcba9), (0x11b577f, 0x14283), (0x18fbbbf, 0x1428b), (0x11b577f, 0x34281), (0x18fbbbf, 0x34289), (0x11b577f, 0x43128), (0xe840fde8, 0x4ab90)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b218
    · exact n5b217
    · exact n5b218
    · exact n5b215
    · exact n5b218
    · exact n5b215
    · exact n5b218
    · exact n5b55

set_option maxHeartbeats 2000000 in
theorem n5b220 : Node true ends5 0x11f737f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x18fbbbf, 0xa41b), (0x18fbbbf, 0x24138), (0x3dddfdd, 0x134a0), (0x18fbbbf, 0x34128), (0x11babbf, 0x3104a), (0x1b2fbf, 0x31248), (0x11b577f, 0x34012)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b215
    · exact n5b215
    · exact n5b208
    · exact n5b215
    · exact n5b216
    · exact n5b219
    · exact n5b218

theorem n5b221 : Node true ends5 0xfde8e440 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b222 : Node true ends5 0x11b2bff := by
  apply step 0 1 2 ![(0x11f737f, 0x38241), (0x3dddfdd, 0x32410), (0x3dddfdd, 0x42301), (0x11f737f, 0x40213), (0x11f737f, 0x32148), (0x18fbbbf, 0x24310), (0x11f737f, 0x14832), (0xfde8e440, 0x9cba8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b220
    · exact n5b208
    · exact n5b208
    · exact n5b220
    · exact n5b220
    · exact n5b215
    · exact n5b220
    · exact n5b221

set_option maxHeartbeats 2000000 in
theorem n5b223 : Node true ends5 0x12f777f := by
  apply step 0 2 3 ![(0x3dddfdd, 0x1240b), (0x3dddfdd, 0x4218b), (0x18fbbbf, 0x24138), (0x11f737f, 0x42301), (0x18fbbbf, 0x42318), (0x12f757f, 0x43210), (0x11b2bff, 0x23418), (0x11f737f, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b208
    · exact n5b215
    · exact n5b220
    · exact n5b215
    · exact n5b79
    · exact n5b222
    · exact n5b220

set_option maxHeartbeats 2000000 in
theorem n5b224 : Node true ends5 0x12f5f3f := by
  apply step 0 1 3 ![(0x3dddfdd, 0x41238), (0x12f777f, 0x24b09), (0x12f777f, 0x43120), (0x12f777f, 0x14203), (0x3dddfdd, 0x214b8), (0x12f777f, 0x34021), (0x12f777f, 0x31428), (0x11f7377, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b223
    · exact n5b223
    · exact n5b223
    · exact n5b208
    · exact n5b223
    · exact n5b223
    · exact n5b209

set_option maxHeartbeats 2000000 in
theorem n5b225 : Node true ends5 0x13c5f5c := by
  apply step 0 1 3 ![(0x3dddfdd, 0xb9ca0), (0x3dddfdd, 0x4201b), (0x12f777f, 0x43120), (0x12f5f3f, 0x43012), (0x12f5f3f, 0x34201), (0x12f777f, 0x34021), (0x12f777f, 0x21034), (0x12f777f, 0x3214)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b208
    · exact n5b223
    · exact n5b224
    · exact n5b224
    · exact n5b223
    · exact n5b223
    · exact n5b223

set_option maxHeartbeats 2000000 in
theorem n5b226 : Node true ends5 0x1acbbbc := by
  apply step 0 2 3 ![(0x3dddfdd, 0x4183a), (0x3dddfdd, 0x1348a), (0x3dddfdd, 0x42839), (0x12f777f, 0x4920b), (0x12f5f3f, 0x4983a), (0x18fbbbf, 0x3148a), (0x13c5f5c, 0x82314), (0x12f777f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b208
    · exact n5b208
    · exact n5b223
    · exact n5b224
    · exact n5b215
    · exact n5b225
    · exact n5b223

set_option maxHeartbeats 2000000 in
theorem n5b227 : Node true ends5 0x1afbbbf := by
  apply step 1 2 3 ![(0x1acbbbc, 0x43210), (0x12f5f3f, 0x18432), (0x18bd5df, 0x24893), (0x12f777f, 0x42318), (0x3dddfdd, 0x82413), (0x18fbbbf, 0x34120), (0x12f5f3f, 0x28341), (0x12f777f, 0x31428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b226
    · exact n5b224
    · exact n5b169
    · exact n5b223
    · exact n5b208
    · exact n5b215
    · exact n5b224
    · exact n5b223

set_option maxHeartbeats 2000000 in
theorem n5b228 : Node true ends5 0x11bcddf := by
  apply step 0 2 3 ![(0x7f684068, 0xc1ba8), (0x1afbbbf, 0x493a), (0x1afbbbf, 0x2490b), (0xfde820e8, 0xc1a8b), (0x1afbbbf, 0x3490a), (0xfde820e8, 0xc1b8a), (0xd810fbd8, 0x3ac89), (0x3dddfdd, 0x30294)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b44
    · exact n5b227
    · exact n5b227
    · exact n5b48
    · exact n5b227
    · exact n5b48
    · exact n5b175
    · exact n5b208

set_option maxHeartbeats 2000000 in
theorem n5b229 : Node true ends5 0x19bcddf := by
  apply step 0 2 4 ![(0x3dddfdd, 0xa81c3), (0x3dddfdd, 0x92c3), (0x1afbbbf, 0x2831c), (0x11b4bfb, 0x32049), (0x3dddfdd, 0x483a9), (0x1afbbbf, 0x493a), (0x1afbbbf, 0x24938), (0x11bcddf, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b208
    · exact n5b227
    · exact n5b138
    · exact n5b208
    · exact n5b227
    · exact n5b227
    · exact n5b228

set_option maxHeartbeats 2000000 in
theorem n5b230 : Node true ends5 0x19bcfdf := by
  apply step 0 1 3 ![(0x19bcddf, 0x4821b), (0x1afbbbf, 0x34201), (0x3dddfdd, 0x23498), (0x19bcddf, 0x2049b), (0x3dddfdd, 0x29304), (0x19bcddf, 0x43210), (0x19bcddf, 0x23498), (0x3dddfdd, 0x20394)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b229
    · exact n5b227
    · exact n5b208
    · exact n5b229
    · exact n5b208
    · exact n5b229
    · exact n5b229
    · exact n5b208

theorem n5b231 : Node true ends5 0xfde8c580 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b232 : Node true ends5 0x11fa3bf := by
  apply step 0 1 4 ![(0x19bcfdf, 0x832c1), (0x3dddfdd, 0x304a1), (0x3dddfdd, 0x34201), (0xfde8c580, 0xb98a4), (0x19bcfdf, 0x38412), (0x19bcfdf, 0x43201), (0x1afbbbf, 0x43120), (0xfde8c580, 0x9cab8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b230
    · exact n5b208
    · exact n5b208
    · exact n5b231
    · exact n5b230
    · exact n5b230
    · exact n5b227
    · exact n5b231

set_option maxHeartbeats 2000000 in
theorem n5b233 : Node true ends5 0x11f8bbf := by
  apply step 0 1 4 ![(0x19bcfdf, 0x832c1), (0x3dddfdd, 0x34210), (0x3dddfdd, 0x34201), (0x11fa3bf, 0x1302c), (0x11fa3bf, 0x83241), (0x19bcfdf, 0x43201), (0x1afbbbf, 0x34210), (0x11fa3bf, 0x43120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b230
    · exact n5b208
    · exact n5b208
    · exact n5b232
    · exact n5b232
    · exact n5b230
    · exact n5b227
    · exact n5b232

theorem n5b234 : Node true ends5 0xfee880e8 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b235 : Node true ends5 0x11b1bff := by
  apply step 0 1 2 ![(0x11f8bbf, 0x14382), (0x19bcfdf, 0x4392), (0x19bcfdf, 0x14382), (0xfee880e8, 0x9acb8), (0x11f8bbf, 0x24389), (0x3dddfdd, 0x41382), (0xfee880e8, 0x98abc), (0x1afbbbf, 0x41328)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b233
    · exact n5b230
    · exact n5b230
    · exact n5b234
    · exact n5b233
    · exact n5b208
    · exact n5b234
    · exact n5b227

set_option maxHeartbeats 2000000 in
theorem n5b236 : Node true ends5 0x11fabbf := by
  apply step 1 2 3 ![(0x19bcfdf, 0x43201), (0x1afbbbf, 0x1483a), (0x1afbbbf, 0x2481b), (0x11fa3bf, 0x42310), (0x1afbbbf, 0x3481a), (0x11fa3bf, 0x43210), (0x11f8bbf, 0x43210), (0x11b1bff, 0x32148)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b230
    · exact n5b227
    · exact n5b227
    · exact n5b232
    · exact n5b227
    · exact n5b232
    · exact n5b233
    · exact n5b235

set_option maxHeartbeats 2000000 in
theorem n5b237 : Node true ends5 0x11fbbbf := by
  apply step 0 2 3 ![(0x19bcfdf, 0x814b2), (0x19bcfdf, 0x43102), (0x1afbbbf, 0x43210), (0x11fb1bf, 0x42310), (0x1afbbbf, 0x42310), (0x11fb1bf, 0x43210), (0x11fabbf, 0x43210), (0x11b1bff, 0x32410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b230
    · exact n5b230
    · exact n5b227
    · exact n5b64
    · exact n5b227
    · exact n5b64
    · exact n5b236
    · exact n5b235

set_option maxHeartbeats 2000000 in
theorem n5b239 : Node true ends5 0x18bd39b := by
  apply step 0 2 3 ![(0x3dddfdd, 0xb8412), (0x11fbbbf, 0xa104b), (0x3dddfdd, 0x824b1), (0x11fbbbf, 0x24b10), (0x11fbbbf, 0x43812), (0x1afbbbf, 0x42398), (0x11fbbbf, 0x1834a), (0x11fbbbf, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b237
    · exact n5b208
    · exact n5b237
    · exact n5b237
    · exact n5b227
    · exact n5b237
    · exact n5b237

set_option maxHeartbeats 2000000 in
theorem n5b240 : Node true ends5 0x18bd9fb := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x19bcfdf, 0x94a3), (0x18bd39b, 0x42389), (0x11fbbbf, 0x42301), (0x11fbbbf, 0x34a89), (0x3dddfdd, 0x42983), (0x11fbbbf, 0x23489), (0x12db1fd, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b230
    · exact n5b239
    · exact n5b237
    · exact n5b237
    · exact n5b208
    · exact n5b237
    · exact n5b82

set_option maxHeartbeats 2000000 in
theorem n5b238 : Node true ends5 0x1f3fbf := by
  apply step 0 1 3 ![(0x11fbbbf, 0x43829), (0x19bcfdf, 0x43298), (0x19bcfdf, 0x12483), (0x11fbbbf, 0x42013), (0x11fbbbf, 0x34829), (0x19bcfdf, 0x34298), (0x11fbbbf, 0x43210), (0x1afbbbf, 0x21438)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b237
    · exact n5b230
    · exact n5b230
    · exact n5b237
    · exact n5b237
    · exact n5b230
    · exact n5b237
    · exact n5b227

set_option maxHeartbeats 2000000 in
theorem n5b241 : Node true ends5 0x11bb1ff := by
  apply step 0 1 2 ![(0x1f3fbf, 0x34a81), (0x3dddfdd, 0x41320), (0x3dddfdd, 0x42301), (0x11fbbbf, 0x41302), (0x11fbbbf, 0x24839), (0x11fbbbf, 0x43201), (0x11fbbbf, 0x43210), (0x1f3fbf, 0x13428)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b238
    · exact n5b208
    · exact n5b208
    · exact n5b237
    · exact n5b237
    · exact n5b237
    · exact n5b237
    · exact n5b238

set_option maxHeartbeats 2000000 in
theorem n5b242 : Node true ends5 0x1afbfbf := by
  apply step 0 1 3 ![(0x19bcfdf, 0x824b1), (0x18bd9fb, 0x42398), (0x3dddfdd, 0x182b4), (0x11bb1ff, 0x41320), (0x1f3fbf, 0x34829), (0x19bcfdf, 0x34201), (0x1afbbbf, 0x43210), (0x11fbbbf, 0x34120)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b230
    · exact n5b240
    · exact n5b208
    · exact n5b241
    · exact n5b238
    · exact n5b230
    · exact n5b227
    · exact n5b237

set_option maxHeartbeats 2000000 in
theorem n5b243 : Node true ends5 0x359f3d9 := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x1afbfbf, 0x14a03), (0x1afbfbf, 0x24903), (0x3dddfdd, 0x134a0), (0x1afbfbf, 0x34182), (0x12dcdad, 0x43021), (0x3dddfdd, 0x183a4), (0x1afbfbf, 0x2349)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b242
    · exact n5b242
    · exact n5b208
    · exact n5b242
    · exact n5b52
    · exact n5b208
    · exact n5b242

set_option maxHeartbeats 2000000 in
theorem n5b244 : Node true ends5 0x12fc5ef := by
  apply step 0 1 4 ![(0x3dddfdd, 0x34218), (0x3dddfdd, 0x24310), (0x1afbfbf, 0x28439), (0x1afbfbf, 0x30429), (0x1afbfbf, 0x43821), (0x1afbfbf, 0x42031), (0x3dddfdd, 0x39204), (0x3dddfdd, 0x29384)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b208
    · exact n5b242
    · exact n5b242
    · exact n5b242
    · exact n5b242
    · exact n5b208
    · exact n5b208

set_option maxHeartbeats 2000000 in
theorem n5b245 : Node true ends5 0x35bfb5b := by
  apply step 0 1 3 ![(0x3dddfdd, 0x4290b), (0x359f3d9, 0x42301), (0x12fc5ef, 0x41238), (0x18bf1fb, 0x14a03), (0x1afbfbf, 0x34812), (0x1afbfbf, 0x34021), (0x35abbfa, 0x1384a), (0x1afbfbf, 0x3140a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b243
    · exact n5b244
    · exact n5b63
    · exact n5b242
    · exact n5b242
    · exact n5b134
    · exact n5b242

set_option maxHeartbeats 2000000 in
theorem n5b246 : Node true ends5 0x161efe := by
  apply step 0 1 3 ![(0x1afbfbf, 0x439a0), (0x35bfb5b, 0x40a39), (0x35bfb5b, 0x41a38), (0x35bfb5b, 0x431a0), (0x35bfb5b, 0x32948), (0x35bfb5b, 0x3094a), (0x35bfb5b, 0x3184a), (0x5e48eca0, 0xac9b8)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b242
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b217

set_option maxHeartbeats 2000000 in
theorem n5b247 : Node true ends5 0x1e36fe := by
  apply step 0 2 3 ![(0x1afbfbf, 0x43a90), (0x161efe, 0x43102), (0x35bfb5b, 0x42839), (0x35bfb5b, 0x43290), (0x35bfb5b, 0x3184a), (0x35bfb5b, 0x30a49), (0x1afbfbf, 0x349a0), (0x161efe, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b242
    · exact n5b246
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b242
    · exact n5b246

set_option maxHeartbeats 2000000 in
theorem n5b248 : Node true ends5 0x1e3efe := by
  apply step 0 1 3 ![(0x1afbfbf, 0x438a1), (0x35bfb5b, 0x4093a), (0x35bfb5b, 0x1284b), (0x35bfb5b, 0x431a0), (0x1afbfbf, 0x348a1), (0x35bfb5b, 0x3094a), (0x35bfb5b, 0x3184a), (0x1e36fe, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b242
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b242
    · exact n5b245
    · exact n5b245
    · exact n5b247

set_option maxHeartbeats 2000000 in
theorem n5b249 : Node true ends5 0x19b9bdf := by
  apply step 0 2 3 ![(0x3dddfdd, 0x4310a), (0x1afbfbf, 0x43021), (0x1afbfbf, 0x8214b), (0x11b95bf, 0x42310), (0x1e3efe, 0x3481a), (0x1afbfbf, 0x34021), (0x1afbfbf, 0x34201), (0x11b9bdf, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b242
    · exact n5b242
    · exact n5b17
    · exact n5b248
    · exact n5b242
    · exact n5b242
    · exact n5b136

set_option maxHeartbeats 2000000 in
theorem n5b250 : Node true ends5 0x11a37fa := by
  apply step 0 1 2 ![(0x19b9bdf, 0x4381a), (0x35bfb5b, 0x90a4b), (0x35bfb5b, 0x1384a), (0x19b9bdf, 0x4183a), (0x19b9bdf, 0x4281b), (0x1afbfbf, 0x41328), (0x35bfb5b, 0x1284b), (0x5e48eca0, 0x8cb9a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b249
    · exact n5b245
    · exact n5b245
    · exact n5b249
    · exact n5b249
    · exact n5b242
    · exact n5b245
    · exact n5b217

set_option maxHeartbeats 2000000 in
theorem n5b251 : Node true ends5 0x12d39fd := by
  apply step 0 2 3 ![(0x11a37fa, 0x41238), (0x1afbfbf, 0x4031a), (0x1afbfbf, 0x2814b), (0x19b9bdf, 0x42039), (0x19b9bdf, 0x3401a), (0x35bfb5b, 0x3104a), (0x11a37fa, 0x32148), (0x1afbfbf, 0x30429)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b250
    · exact n5b242
    · exact n5b242
    · exact n5b249
    · exact n5b249
    · exact n5b245
    · exact n5b250
    · exact n5b242

set_option maxHeartbeats 2000000 in
theorem n5b252 : Node true ends5 0x12d3dfd := by
  apply step 0 1 3 ![(0x3dddfdd, 0x43029), (0x19b9bdf, 0x42039), (0x1afbfbf, 0x43120), (0x1afbfbf, 0x4013a), (0x19b9bdf, 0x34029), (0x11b4bfb, 0x34201), (0x12d39fd, 0x43210), (0x35bfb5b, 0x3104a)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b249
    · exact n5b242
    · exact n5b242
    · exact n5b249
    · exact n5b138
    · exact n5b251
    · exact n5b245

set_option maxHeartbeats 2000000 in
theorem n5b253 : Node true ends5 0x13d3dfd := by
  apply step 0 1 3 ![(0x12d3dfd, 0x43210), (0x1afbfbf, 0x40329), (0x12d3dfd, 0x43120), (0x1afbfbf, 0x4013a), (0x12d3dfd, 0x34210), (0x11b5bfb, 0x34201), (0x12d3dfd, 0x34120), (0x11b5bfb, 0x34102)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b252
    · exact n5b242
    · exact n5b252
    · exact n5b242
    · exact n5b252
    · exact n5b141
    · exact n5b252
    · exact n5b141

set_option maxHeartbeats 2000000 in
theorem n5b254 : Node true ends5 0x33c5ddc := by
  apply step 0 1 2 ![(0x3dddfdd, 0x43829), (0x35bfb5b, 0x394a), (0x35bfb5b, 0x81a4b), (0x35bfb5b, 0xc392), (0x19b9bdf, 0x23049), (0x35bfb5b, 0x294b), (0x13d3dfd, 0x23140), (0x35bfb5b, 0xc293)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b245
    · exact n5b245
    · exact n5b245
    · exact n5b249
    · exact n5b245
    · exact n5b253
    · exact n5b245

set_option maxHeartbeats 2000000 in
theorem n5b255 : Node true ends5 0x33f5ddd := by
  apply step 1 2 3 ![(0x33c5ddc, 0x43210), (0x35bfb5b, 0x32401), (0x1afbfbf, 0x20439), (0x1afbfbf, 0x2013c), (0x1afbfbf, 0x30429), (0x1afbfbf, 0x3012c), (0x19b9bdf, 0x32049), (0x13d3dfd, 0x32410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b254
    · exact n5b245
    · exact n5b242
    · exact n5b242
    · exact n5b242
    · exact n5b242
    · exact n5b249
    · exact n5b253

set_option maxHeartbeats 2000000 in
theorem n5b256 : Node true ends5 0x35bfbfb := by
  apply step 0 2 3 ![(0x3dddfdd, 0x43128), (0x18bd5df, 0x4103a), (0x1afbfbf, 0x41283), (0x35bfb5b, 0x43210), (0x1afbfbf, 0x34812), (0x3dddfdd, 0x40321), (0x3579bdf, 0x34128), (0x33f5ddd, 0x24301)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b208
    · exact n5b169
    · exact n5b242
    · exact n5b245
    · exact n5b242
    · exact n5b208
    · exact n5b97
    · exact n5b255

set_option maxHeartbeats 2000000 in
theorem n5b257 : Node true ends5 0x1abcfef := by
  apply step 0 1 3 ![(0x35bfbfb, 0x8294b), (0x35bfbfb, 0x23940), (0x1abcdaf, 0x2849b), (0x35bfbfb, 0x43120), (0x1afbfbf, 0x3498a), (0x1abcdef, 0x43210), (0x11fa3bf, 0x23849), (0x11bf1fb, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b256
    · exact n5b256
    · exact n5b62
    · exact n5b256
    · exact n5b242
    · exact n5b66
    · exact n5b232
    · exact n5b65

set_option maxHeartbeats 2000000 in
theorem n5b258 : Node true ends5 0x357afff := by
  apply step 0 1 2 ![(0x35bfbfb, 0x32849), (0x35bfbfb, 0x4103a), (0x1abcdef, 0x143a0), (0x3579bdf, 0x43120), (0x35bfbfb, 0x43120), (0x1abcfef, 0x23498), (0x1afbfbf, 0x14230), (0x1afbfbf, 0x23418)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b256
    · exact n5b256
    · exact n5b66
    · exact n5b97
    · exact n5b256
    · exact n5b257
    · exact n5b242
    · exact n5b242

set_option maxHeartbeats 2000000 in
theorem n5b259 : Node true ends5 0x1afddaf := by
  apply step 0 1 4 ![(0x357afff, 0x9238c), (0x3dddfdd, 0x24389), (0x35bfbfb, 0x24831), (0x357afff, 0x30124), (0x357afff, 0x43928), (0x35bfbfb, 0x2489b), (0x357afff, 0x48213), (0x357afff, 0x43021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b258
    · exact n5b208
    · exact n5b256
    · exact n5b258
    · exact n5b258
    · exact n5b256
    · exact n5b258
    · exact n5b258

set_option maxHeartbeats 2000000 in
theorem n5b260 : Node true ends5 0x3dfdfdf := by
  apply step 0 1 3 ![(0x1afddaf, 0x2940b), (0x3dddfdd, 0x43210), (0x35bfb5b, 0x43128), (0x1abcfef, 0x24b9), (0x357afff, 0x32948), (0x1afbfbf, 0x34021), (0x35bfbfb, 0x34128), (0x357afff, 0x32041)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b259
    · exact n5b208
    · exact n5b245
    · exact n5b257
    · exact n5b258
    · exact n5b242
    · exact n5b256
    · exact n5b258

theorem n5b268 : Node true ends5 0x5386248 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b261 : Node true ends5 0x11b377f := by
  apply step 0 2 3 ![(0x3dfdfdf, 0x4183a), (0x3dfdfdf, 0x4103a), (0x3dfdfdf, 0x24183), (0x3dfdfdf, 0x41230), (0x3dfdfdf, 0x34182), (0x3dfdfdf, 0x41320), (0xe840fde8, 0x3ac98), (0x3dfdfdf, 0x32401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b260
    · exact n5b260
    · exact n5b260
    · exact n5b260
    · exact n5b260
    · exact n5b260
    · exact n5b55
    · exact n5b260

theorem n5b262 : Node true ends5 0xfee8e880 := by
  exact last_node (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem n5b263 : Node true ends5 0x11717ff := by
  apply step 0 1 2 ![(0x11b377f, 0x42130), (0x3dfdfdf, 0x43a1), (0x3dfdfdf, 0x143a0), (0x11b377f, 0x14302), (0x3dfdfdf, 0x24390), (0x11b377f, 0x24301), (0x11b377f, 0x24310), (0xfee8e880, 0x89abc)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b261
    · exact n5b260
    · exact n5b260
    · exact n5b261
    · exact n5b260
    · exact n5b261
    · exact n5b261
    · exact n5b262

set_option maxHeartbeats 2000000 in
theorem n5b264 : Node true ends5 0x11f377f := by
  apply step 0 2 3 ![(0x11b377f, 0x43210), (0x11717ff, 0x41032), (0x3dfdfdf, 0x24183), (0x11b577f, 0x24103), (0x3dfdfdf, 0x34182), (0x11b577f, 0x34102), (0x11b377f, 0x34120), (0x11717ff, 0x32410)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b261
    · exact n5b263
    · exact n5b260
    · exact n5b218
    · exact n5b260
    · exact n5b218
    · exact n5b261
    · exact n5b263

set_option maxHeartbeats 2000000 in
theorem n5b265 : Node true ends5 0x11f777f := by
  apply step 0 2 3 ![(0x3dfdfdf, 0x4183a), (0x3dfdfdf, 0x14b2), (0x3dfdfdf, 0x241b0), (0x11f737f, 0x42301), (0x3dfdfdf, 0x341a0), (0x11f737f, 0x43201), (0x11b377f, 0x34120), (0x11f377f, 0x43201)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b260
    · exact n5b260
    · exact n5b260
    · exact n5b220
    · exact n5b260
    · exact n5b220
    · exact n5b261
    · exact n5b264

set_option maxHeartbeats 2000000 in
theorem n5b266 : Node true ends5 0x11b37ff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x43928), (0x3dfdfdf, 0x32410), (0x3dfdfdf, 0x13482), (0x11f777f, 0x40213), (0x3dfdfdf, 0x42390), (0x11f777f, 0x31042), (0x11b2bff, 0x14238), (0x11b377f, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b260
    · exact n5b260
    · exact n5b260
    · exact n5b265
    · exact n5b260
    · exact n5b265
    · exact n5b222
    · exact n5b261

set_option maxHeartbeats 2000000 in
theorem n5b267 : Node true ends5 0x13f5f7f := by
  apply step 0 1 3 ![(0x3dfdfdf, 0x42839), (0x11b37ff, 0x42301), (0x3dfdfdf, 0x42138), (0x11f737f, 0x41302), (0x3dfdfdf, 0x34290), (0x12f777f, 0x34021), (0x11b37ff, 0x32410), (0x11f777f, 0x34021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b260
    · exact n5b266
    · exact n5b260
    · exact n5b220
    · exact n5b260
    · exact n5b223
    · exact n5b266
    · exact n5b265

set_option maxHeartbeats 2000000 in
theorem n5b269 : Node true ends5 0x3586468 := by
  apply step 0 3 4 ![(0x5386248, 0x1243), (0x13f5f7f, 0xacb90), (0x13f5f7f, 0x318ca), (0x13f5f7f, 0x2314), (0x13f5f7f, 0x428b9), (0x13f5f7f, 0x1423), (0x3dfdfdf, 0x9a8c3), (0x13f5f7f, 0x43021)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b268
    · exact n5b267
    · exact n5b267
    · exact n5b267
    · exact n5b267
    · exact n5b267
    · exact n5b260
    · exact n5b267

set_option maxHeartbeats 2000000 in
theorem n5b270 : Node true ends5 0x3587478 := by
  apply step 0 1 4 ![(0x3586468, 0x43210), (0x13f5f7f, 0x20341), (0x13f5f7f, 0x13c8a), (0x3dfdfdf, 0xabc90), (0x13f5f7f, 0xa89b4), (0x13f5f7f, 0x43021), (0x13f5f7f, 0x42130), (0x13f5f7f, 0x1423)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b269
    · exact n5b267
    · exact n5b267
    · exact n5b260
    · exact n5b267
    · exact n5b267
    · exact n5b267
    · exact n5b267

set_option maxHeartbeats 2000000 in
theorem n5b271 : Node true ends5 0x3587778 := by
  apply step 1 2 4 ![(0x3587478, 0x43210), (0x3dfdfdf, 0x130a4), (0x13f5f7f, 0x29bc), (0x13f5f7f, 0x13204), (0x13f5f7f, 0x34012), (0x13f5f7f, 0x10432), (0x3dfdfdf, 0x42093), (0x13f5f7f, 0x42130)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b270
    · exact n5b260
    · exact n5b267
    · exact n5b267
    · exact n5b267
    · exact n5b267
    · exact n5b260
    · exact n5b267

set_option maxHeartbeats 2000000 in
theorem n5b272 : Node true ends5 0x35a777a := by
  apply step 1 2 3 ![(0x3587778, 0x43210), (0x13f5f7f, 0x1423), (0x3dfdfdf, 0x24093), (0x13f5f7f, 0x42130), (0x13f5f7f, 0x43a89), (0x3dfdfdf, 0x134a0), (0x13f5f7f, 0x20341), (0x13f5f7f, 0x13204)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b271
    · exact n5b267
    · exact n5b260
    · exact n5b267
    · exact n5b267
    · exact n5b260
    · exact n5b267
    · exact n5b267

set_option maxHeartbeats 2000000 in
theorem n5b273 : Node true ends5 0x35f777f := by
  apply step 0 2 3 ![(0x35a777a, 0x43210), (0x13f5f7f, 0x10432), (0x13f5f7f, 0x42130), (0x1afbbbf, 0x2041b), (0x3dfdfdf, 0x314a0), (0x13f5f7f, 0x34012), (0x13f5f7f, 0x31240), (0x13f5f7f, 0x20341)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b272
    · exact n5b267
    · exact n5b267
    · exact n5b227
    · exact n5b260
    · exact n5b267
    · exact n5b267
    · exact n5b267

set_option maxHeartbeats 2000000 in
theorem n5b274 : Node true ends5 0x12f3b7f := by
  apply step 0 2 3 ![(0x35f777f, 0x32148), (0x35f777f, 0x32410), (0x35f777f, 0x28413), (0x35f777f, 0x20143), (0x35f777f, 0x38142), (0x35f777f, 0x30412), (0x35f777f, 0x41238), (0x35f777f, 0x41320)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b273
    · exact n5b273
    · exact n5b273
    · exact n5b273
    · exact n5b273
    · exact n5b273
    · exact n5b273
    · exact n5b273

set_option maxHeartbeats 2000000 in
theorem n5b275 : Node true ends5 0x12f3bff := by
  apply step 0 1 2 ![(0x35f777f, 0x3a489), (0x12d39fd, 0x43210), (0x35f777f, 0x23418), (0x3dfdfdf, 0x13402), (0x35f777f, 0x14328), (0x3dfdfdf, 0x24301), (0x35f777f, 0x43218), (0x12f3b7f, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b273
    · exact n5b251
    · exact n5b273
    · exact n5b260
    · exact n5b273
    · exact n5b260
    · exact n5b273
    · exact n5b274

set_option maxHeartbeats 2000000 in
theorem n5b276 : Node true ends5 0x35f77ff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x43829), (0x3dfdfdf, 0x43029), (0x19bcfdf, 0x134a0), (0x3dfdfdf, 0x104a3), (0x19bcfdf, 0x24390), (0x3dfdfdf, 0x20394), (0x12f3bff, 0x21438), (0x35f777f, 0x43210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b260
    · exact n5b260
    · exact n5b230
    · exact n5b260
    · exact n5b230
    · exact n5b260
    · exact n5b275
    · exact n5b273

set_option maxHeartbeats 2000000 in
theorem n5b277 : Node true ends5 0x13fafff := by
  apply step 0 1 2 ![(0x35f77ff, 0x34812), (0x3dfdfdf, 0x43029), (0x35f77ff, 0x43128), (0x3dfdfdf, 0x43120), (0x35f77ff, 0x42183), (0x35f77ff, 0x32490), (0x35f77ff, 0x32481), (0x12f3bff, 0x32418)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b276
    · exact n5b260
    · exact n5b276
    · exact n5b260
    · exact n5b276
    · exact n5b276
    · exact n5b276
    · exact n5b275

set_option maxHeartbeats 2000000 in
theorem n5b278 : Node true ends5 0x33f5aaa := by
  apply step 0 1 2 ![(0x13fafff, 0x43218), (0x35f77ff, 0x34012), (0x13f9595, 0x41328), (0x13fafff, 0x1304a), (0x13fafff, 0x42318), (0x35f77ff, 0x24013), (0x13fafff, 0x13248), (0x1a9acfc, 0x2140b)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b277
    · exact n5b276
    · exact n5b121
    · exact n5b277
    · exact n5b277
    · exact n5b276
    · exact n5b277
    · exact n5b191

set_option maxHeartbeats 2000000 in
theorem n5b279 : Node true ends5 0x33cd5d4 := by
  apply step 0 1 2 ![(0x33f5aaa, 0xca90b), (0x13fafff, 0xa9c3), (0x35f77ff, 0xacb09), (0x35f77ff, 0xa0bc9), (0x35f77ff, 0x9cb0a), (0x35f77ff, 0x90bca), (0x33f5aaa, 0x42138), (0x13fafff, 0x321c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b278
    · exact n5b277
    · exact n5b276
    · exact n5b276
    · exact n5b276
    · exact n5b276
    · exact n5b278
    · exact n5b277

set_option maxHeartbeats 2000000 in
theorem n5b280 : Node true ends5 0x36a7f6a := by
  apply step 1 2 3 ![(0x33cd5d4, 0xb8a94), (0x18bd8fa, 0x140a3), (0x18bd8fa, 0x24093), (0x13fafff, 0x8b249), (0x13fafff, 0x43a81), (0x35f77ff, 0x31402), (0x35f77ff, 0x32401), (0x33f5aaa, 0x32140)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b279
    · exact n5b181
    · exact n5b181
    · exact n5b277
    · exact n5b277
    · exact n5b276
    · exact n5b276
    · exact n5b278

set_option maxHeartbeats 2000000 in
theorem n5b281 : Node true ends5 0x36e7f6e := by
  apply step 0 2 3 ![(0x36a7f6a, 0x43210), (0x35f77ff, 0x14032), (0x13fafff, 0x42138), (0x18bd9fb, 0x24093), (0x3dfdfdf, 0x43281), (0x13fafff, 0x3014a), (0x13fafff, 0x32148), (0x35f77ff, 0x23041)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b280
    · exact n5b276
    · exact n5b277
    · exact n5b240
    · exact n5b260
    · exact n5b277
    · exact n5b277
    · exact n5b276

set_option maxHeartbeats 2000000 in
theorem n5b282 : Node true ends5 0x37f7f7f := by
  apply step 0 1 3 ![(0x36e7f6e, 0x43210), (0x19bcfdf, 0x24b1), (0x13fafff, 0x41238), (0x1afbfbf, 0x1042b), (0x3dfdfdf, 0x34281), (0x13fafff, 0x30249), (0x13fafff, 0x31248), (0x35f77ff, 0x31402)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b281
    · exact n5b230
    · exact n5b277
    · exact n5b242
    · exact n5b260
    · exact n5b277
    · exact n5b277
    · exact n5b276

set_option maxHeartbeats 2000000 in
theorem n5b283 : Node true ends5 0x677eeff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x983a4), (0x18fb3bf, 0x34902), (0x18fb3bf, 0x43182), (0x3dfdfdf, 0x104a3), (0x37f7f7f, 0x98324), (0x3579bdf, 0x23490), (0x3579bdf, 0x24318), (0x37f7f7f, 0x10423)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b260
    · exact n5b173
    · exact n5b173
    · exact n5b260
    · exact n5b282
    · exact n5b97
    · exact n5b97
    · exact n5b282

set_option maxHeartbeats 2000000 in
theorem n5b284 : Node true ends5 0x35fafff := by
  apply step 0 1 2 ![(0x3dfdfdf, 0x34829), (0x3dfdfdf, 0x43029), (0x3579bdf, 0x34128), (0x3579bdf, 0x43120), (0x3dfdfdf, 0x43218), (0x3dfdfdf, 0x34210), (0x37f7f7f, 0x43218), (0x37f7f7f, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b260
    · exact n5b260
    · exact n5b97
    · exact n5b97
    · exact n5b260
    · exact n5b260
    · exact n5b282
    · exact n5b282

set_option maxHeartbeats 2000000 in
theorem n5b285 : Node true ends5 0x3ddf5d5 := by
  apply step 1 2 3 ![(0x37f7f7f, 0x9b0ac), (0x12fdd1d, 0xa10b4), (0x677eeff, 0x90b24), (0x35fafff, 0x42103), (0x35fafff, 0x304a1), (0x677eeff, 0xa0c31), (0x1acddfc, 0x9cb2), (0x677eeff, 0x30142)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b282
    · exact n5b155
    · exact n5b283
    · exact n5b284
    · exact n5b284
    · exact n5b283
    · exact n5b159
    · exact n5b283

set_option maxHeartbeats 2000000 in
theorem n5b286 : Node true ends5 0x676fefe := by
  apply step 0 2 3 ![(0x3ddf5d5, 0xa8b94), (0x3ddf5d5, 0xa9b84), (0x35fafff, 0x284b1), (0x35fafff, 0x40213), (0x1adddfd, 0x43128), (0x1abcbfb, 0x34092), (0x35bfb5b, 0x32849), (0x36e7f6e, 0x32401)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b285
    · exact n5b285
    · exact n5b284
    · exact n5b284
    · exact n5b165
    · exact n5b150
    · exact n5b245
    · exact n5b281

set_option maxHeartbeats 2000000 in
theorem n5b287 : Node true ends5 0x777ffff := by
  apply step 0 1 2 ![(0x676fefe, 0x43210), (0x3dfdfdf, 0x43029), (0x3dfdfdf, 0x43128), (0x3dfdfdf, 0x104a3), (0x677eeff, 0x42310), (0x35fafff, 0x42031), (0x35fafff, 0x42130), (0x37f7f7f, 0x10423)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b286
    · exact n5b260
    · exact n5b260
    · exact n5b260
    · exact n5b283
    · exact n5b284
    · exact n5b284
    · exact n5b282

set_option maxHeartbeats 2000000 in
theorem n5b288 : Node true ends5 0x33fd5d5 := by
  apply step 1 2 3 ![(0x33cd5d4, 0x43210), (0x777ffff, 0x140ab), (0x777ffff, 0x2409b), (0x777ffff, 0xb0c21), (0x777ffff, 0x340a9), (0x777ffff, 0xa31c0), (0x777ffff, 0x932c0), (0x777ffff, 0x3210c)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b279
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287

set_option maxHeartbeats 2000000 in
theorem n5b289 : Node true ends5 0x3d5ffd5 := by
  apply step 1 2 3 ![(0x33fd5d5, 0xb0a94), (0x777ffff, 0xa14b0), (0x777ffff, 0x924b0), (0x777ffff, 0xb0421), (0x777ffff, 0x340a9), (0x777ffff, 0x1a034), (0x777ffff, 0x29034), (0x33fd5d5, 0x34210)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b288
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b288

set_option maxHeartbeats 2000000 in
theorem n5b290 : Node true ends5 0x3cff555 := by
  apply step 1 2 3 ![(0x777ffff, 0x9b042), (0x777ffff, 0x1a043), (0x777ffff, 0xb29c0), (0x3d5ffd5, 0x14230), (0x3d5ffd5, 0x94320), (0x777ffff, 0xa31c0), (0x3d5ffd5, 0x34210), (0x3d5ffd5, 0x24390)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b289
    · exact n5b289
    · exact n5b287
    · exact n5b289
    · exact n5b289

set_option maxHeartbeats 2000000 in
theorem n5b291 : Node true ends5 0x3ddffdd := by
  apply step 0 2 3 ![(0x3cff555, 0xba984), (0x3d5ffd5, 0x43210), (0x777ffff, 0x2489b), (0x777ffff, 0x42031), (0x777ffff, 0x3418a), (0x777ffff, 0x94a3), (0x777ffff, 0x34128), (0x777ffff, 0x32041)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b290
    · exact n5b289
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287

set_option maxHeartbeats 2000000 in
theorem n5b292 : Node true ends5 0x7f7f7f7 := by
  apply step 0 2 3 ![(0x3ddffdd, 0x1a0b4), (0x3ddffdd, 0xa1b4), (0x3ddffdd, 0x42381), (0x777ffff, 0x14b2), (0x777ffff, 0x3418a), (0x777ffff, 0x34a1), (0x3ddffdd, 0x32481), (0x777ffff, 0x30124)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b291
    · exact n5b291
    · exact n5b291
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b291
    · exact n5b287

set_option maxHeartbeats 2000000 in
theorem n5b293 : Node true ends5 0xfffffff := by
  apply step 0 1 2 ![(0x7f7f7f7, 0x43298), (0x7f7f7f7, 0x43290), (0x7f7f7f7, 0x43218), (0x7f7f7f7, 0x43210), (0x777ffff, 0x24398), (0x777ffff, 0x24390), (0x777ffff, 0x24318), (0x777ffff, 0x24310)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b292
    · exact n5b292
    · exact n5b292
    · exact n5b292
    · exact n5b287
    · exact n5b287
    · exact n5b287
    · exact n5b287

set_option maxHeartbeats 2000000 in
theorem n5b294 : Node true ends5 0xffffffff := by
  apply step 0 1 2 ![(0xfffffff, 0xa9843), (0xfffffff, 0xa9043), (0xfffffff, 0xa1843), (0xfffffff, 0xa1043), (0xfffffff, 0x29843), (0xfffffff, 0x29043), (0xfffffff, 0x21843), (0xfffffff, 0x21043)]
  · unfold Verify
    decide +kernel
  · intro q
    fin_cases q
    · exact n5b293
    · exact n5b293
    · exact n5b293
    · exact n5b293
    · exact n5b293
    · exact n5b293
    · exact n5b293
    · exact n5b293

theorem root5a : Node false ends5 0xffffffff := n5a294

theorem root5b : Node true ends5 0xffffffff := n5b294

end TenVC