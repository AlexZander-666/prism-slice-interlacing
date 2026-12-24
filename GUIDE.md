# Guide to the Lean declarations

Each row links a name in the paper to the corresponding source line.
Main theorem:  [Prism.geometric_unit_split](formal/Prism/GeometricSplit.lean#L28).
由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。

## Reduction to signs at the same root

|Paper|Lean source|
|---|---|
| closed_points | [Prism/Counts.lean L64](formal/Prism/Counts.lean#L64) |
| ehrhart_extension | [Prism/FreeLift.lean L134](formal/Prism/FreeLift.lean#L134) |
| normalized | [Prism/Degree.lean L89](formal/Prism/Degree.lean#L89) |
| signList_of_cells | [Prism/Cells.lean L31](formal/Prism/Cells.lean#L31) |
| marked_interlaces | [Prism/Target.lean L61](formal/Prism/Target.lean#L61) |
| card_parts | [Prism/Counts.lean L109](formal/Prism/Counts.lean#L109) |
| count_split | [Prism/Counts.lean L159](formal/Prism/Counts.lean#L159) |
| edge_value | [Prism/Marked.lean L44](formal/Prism/Marked.lean#L44) |
| marked_right_sign | [Prism/Marked.lean L99](formal/Prism/Marked.lean#L99) |
| phase_at_root | [Prism/Phase.lean L25](formal/Prism/Phase.lean#L25) |
| phase_gap | [Prism/Cells.lean L81](formal/Prism/Cells.lean#L81) |
| CentralControl.grid | [Prism/Axis.lean L96](formal/Prism/Axis.lean#L96) |

## The filter and the direct comparison

|Paper|Lean source|
|---|---|
| sieve_sum | [Prism/Sieve.lean L35](formal/Prism/Sieve.lean#L35) |
| row_trace | [Prism/MarkedTerms.lean L28](formal/Prism/MarkedTerms.lean#L28) |
| pair_error | [Prism/MarkedTerms.lean L81](formal/Prism/MarkedTerms.lean#L81) |
| folded_majorant | [Prism/FoldSum.lean L52](formal/Prism/FoldSum.lean#L52) |
| joint_free | [Prism/FoldSum.lean L90](formal/Prism/FoldSum.lean#L90) |
| joint_direct | [Prism/Direct.lean L76](formal/Prism/Direct.lean#L76) |

## An effective bound at every fixed level

|Paper|Lean source|
|---|---|
| Switch.weighted | [Prism/Switch.lean L36](formal/Prism/Switch.lean#L36) |
| RatioOrder.separate | [Prism/Signs.lean L19](formal/Prism/Signs.lean#L19) |
| negD_order | [Prism/DerivativeRatio.lean L30](formal/Prism/DerivativeRatio.lean#L30) |
| Signs.sample | [Prism/Signs.lean L52](formal/Prism/Signs.lean#L52) |
| Signs.interior | [Prism/Signs.lean L63](formal/Prism/Signs.lean#L63) |
| fixed_approx | [Prism/FixedValue.lean L50](formal/Prism/FixedValue.lean#L50) |
| actual_at_zero | [Prism/Signs.lean L76](formal/Prism/Signs.lean#L76) |
| explicit_fit | [Prism/ExplicitFit.lean L60](formal/Prism/ExplicitFit.lean#L60) |
| level_two_coupling | [Prism/LevelTwo.lean L88](formal/Prism/LevelTwo.lean#L88) |
| explicit_sign_list | [Prism/ExplicitMiddle.lean L71](formal/Prism/ExplicitMiddle.lean#L71) |
| explicit_fixed | [Prism/ExplicitMiddle.lean L83](formal/Prism/ExplicitMiddle.lean#L83) |

## A finite signed sum and its change under a split

|Paper|Lean source|
|---|---|
| spin_zed | [Prism/LabelTurn.lean L40](formal/Prism/LabelTurn.lean#L40) |
| spun_delta | [Prism/LogStep.lean L47](formal/Prism/LogStep.lean#L47) |
| Profile.pick_major | [Prism/PickMajor.lean L13](formal/Prism/PickMajor.lean#L13) |
| Profile.spun | [Prism/LogBound.lean L27](formal/Prism/LogBound.lean#L27) |
| Profile.sharp | [Prism/StrongSpin.lean L14](formal/Prism/StrongSpin.lean#L14) |
| Profile.log_bound | [Prism/Family.lean L44](formal/Prism/Family.lean#L44) |
| Profile.remove | [Prism/Removal.lean L40](formal/Prism/Removal.lean#L40) |
| Parametric.split | [Prism/Amplitude.lean L40](formal/Prism/Amplitude.lean#L40) |
| Scale.log_amp | [Prism/ScaleAmp.lean L61](formal/Prism/ScaleAmp.lean#L61) |
| Scale.ratio | [Prism/ScaleAmp.lean L53](formal/Prism/ScaleAmp.lean#L53) |
| Profile.positive | [Prism/PositiveAmp.lean L46](formal/Prism/PositiveAmp.lean#L46) |

## Two growing blocks of roots

|Paper|Lean source|
|---|---|
| floorExtra_rate | [Prism/BoxRatio.lean L20](formal/Prism/BoxRatio.lean#L20) |
| ways_rate | [Prism/BoxRatio.lean L38](formal/Prism/BoxRatio.lean#L38) |
| strip_pair | [Prism/Strip.lean L34](formal/Prism/Strip.lean#L34) |
| Scale.ratio | [Prism/ScaleAmp.lean L53](formal/Prism/ScaleAmp.lean#L53) |
| Profile.positive | [Prism/PositiveAmp.lean L46](formal/Prism/PositiveAmp.lean#L46) |
| tilted_full | [Prism/GuideTail.lean L39](formal/Prism/GuideTail.lean#L39) |
| steps_full | [Prism/AllSteps.lean L34](formal/Prism/AllSteps.lean#L34) |
| freeStep_pair_cost | [Prism/PairCollect.lean L20](formal/Prism/PairCollect.lean#L20) |
| seam_center | [Prism/EndFinal.lean L8](formal/Prism/EndFinal.lean#L8) |
| both_ends | [Prism/EndFinal.lean L30](formal/Prism/EndFinal.lean#L30) |
| Large.find_seam | [Prism/Seam.lean L80](formal/Prism/Seam.lean#L80) |
| marked_edge_sign | [Prism/Marked.lean L80](formal/Prism/Marked.lean#L80) |
| Seam.phase | [Prism/SeamAngle.lean L83](formal/Prism/SeamAngle.lean#L83) |
| joint_sign_list | [Prism/Joint.lean L25](formal/Prism/Joint.lean#L25) |

## The remaining central interval

|Paper|Lean source|
|---|---|
| core_family | [Prism/CoreDecay.lean L29](formal/Prism/CoreDecay.lean#L29) |
| Thin.keep_sum | [Prism/FoldValues.lean L9](formal/Prism/FoldValues.lean#L9) |
| Thin.row_split | [Prism/FoldValues.lean L21](formal/Prism/FoldValues.lean#L21) |
| Thin.accurate | [Prism/FoldValues.lean L46](formal/Prism/FoldValues.lean#L46) |
| Transport.pair | [Prism/CoreFee.lean L19](formal/Prism/CoreFee.lean#L19) |
| Thin.retained | [Prism/BandPair.lean L32](formal/Prism/BandPair.lean#L32) |
| coupling_of_band | [Prism/BandJoin.lean L13](formal/Prism/BandJoin.lean#L13) |
| slow_full | [Prism/Final.lean L6](formal/Prism/Final.lean#L6) |

## The uniform threshold

|Paper|Lean source|
|---|---|
| linearC_exp | [Prism/LinearGap.lean L20](formal/Prism/LinearGap.lean#L20) |
| split_certificate | [Prism/Final.lean L28](formal/Prism/Final.lean#L28) |
| linear_uniform | [Prism/Final.lean L17](formal/Prism/Final.lean#L17) |
| lattice_finite | [Prism/Vector.lean L77](formal/Prism/Vector.lean#L77) |
| lattice_size | [Prism/Vector.lean L66](formal/Prism/Vector.lean#L66) |
| unitSplit_coordinates | [Prism/Statement.lean L12](formal/Prism/Statement.lean#L12) |
| combined_certificate | [Prism/Statement.lean L50](formal/Prism/Statement.lean#L50) |
| uniform_linear_split | [Prism/Statement.lean L69](formal/Prism/Statement.lean#L69) |
| geometric_lattice | [Prism/Geometry.lean L36](formal/Prism/Geometry.lean#L36) |
| slice_dimension | [Prism/Geometry.lean L119](formal/Prism/Geometry.lean#L119) |
| geometric_unit_split | [Prism/GeometricSplit.lean L28](formal/Prism/GeometricSplit.lean#L28) |
