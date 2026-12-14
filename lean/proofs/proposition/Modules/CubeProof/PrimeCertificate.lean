import CubeProof.PrimeCheck0
import CubeProof.PrimeCheck1
import CubeProof.PrimeCheck2
import CubeProof.PrimeCheck3
import CubeProof.PrimeCheck4
import CubeProof.PrimeCheck5
import CubeProof.PrimeCheck6

namespace CubeProof

theorem verifiedPrimeBlock (b : Fin 161) : primeBlock b := by
  fin_cases b
  · exact verifiedPrimeBlock0
  · exact verifiedPrimeBlock1
  · exact verifiedPrimeBlock2
  · exact verifiedPrimeBlock3
  · exact verifiedPrimeBlock4
  · exact verifiedPrimeBlock5
  · exact verifiedPrimeBlock6
  · exact verifiedPrimeBlock7
  · exact verifiedPrimeBlock8
  · exact verifiedPrimeBlock9
  · exact verifiedPrimeBlock10
  · exact verifiedPrimeBlock11
  · exact verifiedPrimeBlock12
  · exact verifiedPrimeBlock13
  · exact verifiedPrimeBlock14
  · exact verifiedPrimeBlock15
  · exact verifiedPrimeBlock16
  · exact verifiedPrimeBlock17
  · exact verifiedPrimeBlock18
  · exact verifiedPrimeBlock19
  · exact verifiedPrimeBlock20
  · exact verifiedPrimeBlock21
  · exact verifiedPrimeBlock22
  · exact verifiedPrimeBlock23
  · exact verifiedPrimeBlock24
  · exact verifiedPrimeBlock25
  · exact verifiedPrimeBlock26
  · exact verifiedPrimeBlock27
  · exact verifiedPrimeBlock28
  · exact verifiedPrimeBlock29
  · exact verifiedPrimeBlock30
  · exact verifiedPrimeBlock31
  · exact verifiedPrimeBlock32
  · exact verifiedPrimeBlock33
  · exact verifiedPrimeBlock34
  · exact verifiedPrimeBlock35
  · exact verifiedPrimeBlock36
  · exact verifiedPrimeBlock37
  · exact verifiedPrimeBlock38
  · exact verifiedPrimeBlock39
  · exact verifiedPrimeBlock40
  · exact verifiedPrimeBlock41
  · exact verifiedPrimeBlock42
  · exact verifiedPrimeBlock43
  · exact verifiedPrimeBlock44
  · exact verifiedPrimeBlock45
  · exact verifiedPrimeBlock46
  · exact verifiedPrimeBlock47
  · exact verifiedPrimeBlock48
  · exact verifiedPrimeBlock49
  · exact verifiedPrimeBlock50
  · exact verifiedPrimeBlock51
  · exact verifiedPrimeBlock52
  · exact verifiedPrimeBlock53
  · exact verifiedPrimeBlock54
  · exact verifiedPrimeBlock55
  · exact verifiedPrimeBlock56
  · exact verifiedPrimeBlock57
  · exact verifiedPrimeBlock58
  · exact verifiedPrimeBlock59
  · exact verifiedPrimeBlock60
  · exact verifiedPrimeBlock61
  · exact verifiedPrimeBlock62
  · exact verifiedPrimeBlock63
  · exact verifiedPrimeBlock64
  · exact verifiedPrimeBlock65
  · exact verifiedPrimeBlock66
  · exact verifiedPrimeBlock67
  · exact verifiedPrimeBlock68
  · exact verifiedPrimeBlock69
  · exact verifiedPrimeBlock70
  · exact verifiedPrimeBlock71
  · exact verifiedPrimeBlock72
  · exact verifiedPrimeBlock73
  · exact verifiedPrimeBlock74
  · exact verifiedPrimeBlock75
  · exact verifiedPrimeBlock76
  · exact verifiedPrimeBlock77
  · exact verifiedPrimeBlock78
  · exact verifiedPrimeBlock79
  · exact verifiedPrimeBlock80
  · exact verifiedPrimeBlock81
  · exact verifiedPrimeBlock82
  · exact verifiedPrimeBlock83
  · exact verifiedPrimeBlock84
  · exact verifiedPrimeBlock85
  · exact verifiedPrimeBlock86
  · exact verifiedPrimeBlock87
  · exact verifiedPrimeBlock88
  · exact verifiedPrimeBlock89
  · exact verifiedPrimeBlock90
  · exact verifiedPrimeBlock91
  · exact verifiedPrimeBlock92
  · exact verifiedPrimeBlock93
  · exact verifiedPrimeBlock94
  · exact verifiedPrimeBlock95
  · exact verifiedPrimeBlock96
  · exact verifiedPrimeBlock97
  · exact verifiedPrimeBlock98
  · exact verifiedPrimeBlock99
  · exact verifiedPrimeBlock100
  · exact verifiedPrimeBlock101
  · exact verifiedPrimeBlock102
  · exact verifiedPrimeBlock103
  · exact verifiedPrimeBlock104
  · exact verifiedPrimeBlock105
  · exact verifiedPrimeBlock106
  · exact verifiedPrimeBlock107
  · exact verifiedPrimeBlock108
  · exact verifiedPrimeBlock109
  · exact verifiedPrimeBlock110
  · exact verifiedPrimeBlock111
  · exact verifiedPrimeBlock112
  · exact verifiedPrimeBlock113
  · exact verifiedPrimeBlock114
  · exact verifiedPrimeBlock115
  · exact verifiedPrimeBlock116
  · exact verifiedPrimeBlock117
  · exact verifiedPrimeBlock118
  · exact verifiedPrimeBlock119
  · exact verifiedPrimeBlock120
  · exact verifiedPrimeBlock121
  · exact verifiedPrimeBlock122
  · exact verifiedPrimeBlock123
  · exact verifiedPrimeBlock124
  · exact verifiedPrimeBlock125
  · exact verifiedPrimeBlock126
  · exact verifiedPrimeBlock127
  · exact verifiedPrimeBlock128
  · exact verifiedPrimeBlock129
  · exact verifiedPrimeBlock130
  · exact verifiedPrimeBlock131
  · exact verifiedPrimeBlock132
  · exact verifiedPrimeBlock133
  · exact verifiedPrimeBlock134
  · exact verifiedPrimeBlock135
  · exact verifiedPrimeBlock136
  · exact verifiedPrimeBlock137
  · exact verifiedPrimeBlock138
  · exact verifiedPrimeBlock139
  · exact verifiedPrimeBlock140
  · exact verifiedPrimeBlock141
  · exact verifiedPrimeBlock142
  · exact verifiedPrimeBlock143
  · exact verifiedPrimeBlock144
  · exact verifiedPrimeBlock145
  · exact verifiedPrimeBlock146
  · exact verifiedPrimeBlock147
  · exact verifiedPrimeBlock148
  · exact verifiedPrimeBlock149
  · exact verifiedPrimeBlock150
  · exact verifiedPrimeBlock151
  · exact verifiedPrimeBlock152
  · exact verifiedPrimeBlock153
  · exact verifiedPrimeBlock154
  · exact verifiedPrimeBlock155
  · exact verifiedPrimeBlock156
  · exact verifiedPrimeBlock157
  · exact verifiedPrimeBlock158
  · exact verifiedPrimeBlock159
  · exact verifiedPrimeBlock160

theorem primeMask_correct (n : ℕ) (hn : n < 20608) :
    primeMask.testBit n = true ↔ greedyCubeProperty (greedyDistinctPrimeSum n) := by
  let block : Fin 161 := ⟨n / 128, by omega⟩
  let column : Fin 128 := ⟨n % 128, by omega⟩
  have hdecompose : 128 * block.val + column.val = n := by
    change 128 * (n / 128) + n % 128 = n
    omega
  obtain ⟨hbound, hbit⟩ := verifiedPrimeBlock block column
  rw [hdecompose] at hbound hbit
  rw [← hbit, cubeSmall_correct hbound, primeSum_correct]

end CubeProof
