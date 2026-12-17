import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials
variable (p : ℕ)

structure CompleteWoundSetting (KK : Type u) [NormedField KK] [IsUltrametricDist KK] where
  K' : Subfield KK
  L : Subfield KK
  cpl : IsComplete (K' : Set KK)
  F : PerfectPBasisTriangularFrame p K'
  sph : Desingularization.AbsorbingWords.SphericallyComplete F.P
  ac : IsAlgClosed F.P
  h : Fin F.m → KK
  h_mem : ∀ l, h l ∈ L
  x_le : ∀ a, ‖∑ l, (F.M a l : KK) * h l‖ ≤ 1
  orth : ∀ (c : Fin F.m → K') a, ‖c a‖ ≤ ‖∑ b, (c b : KK) * ∑ l, (F.M b l : KK) * h l‖
  N : ℕ
  I_eq : ∀ G : MvPolynomial (Fin F.m) K', G ∈ Submodule.span K' F.I ↔
    G.totalDegree ≤ N ∧ eval₂ K'.subtype h G = 0
  e : ℕ
  s : Fin e → K'
  opb : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p s
  s_mem : ∀ i, (s i : KK) ∈ F.P.map K'.subtype ⊔ L
  Kc : Subfield K'
  Kc_eq : (Kc : Set K') = closure ((F.P ⊔ Subfield.closure (Set.range s) : Subfield K') : Set K')
  θ₀ : K'
  sep : IsSeparable Kc θ₀
  B_le : F.B ≤ Kc ⊔ Subfield.closure {θ₀}
  i : ℕ
  τ : Fin i → KK
  alg : ∀ y ∈ L, IsAlgebraic (Kc.map K'.subtype ⊔ Subfield.closure (Set.range τ) : Subfield KK) y
  Y : Fin i → MvPolynomial (Fin F.m) K'
  Y_le : ∀ l β, ‖(Y l).coeff β‖ ≤ 1
  Y_ind : ∀ (G : MvPolynomial (Fin i) K') β, ‖G.coeff β‖ ≤
    ‖eval₂ K'.subtype (fun l => eval₂ K'.subtype (fun a => ∑ l', (F.M a l' : KK) * h l') (Y l)) G‖

end Desingularization.LogResolution.AdditivePolynomials
