import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedChartResidueMaps
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedCoefficients

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

section
variable {R : Type u} [CommRing R] {W : Type} [AddCommGroup W] {n : ℕ}

def CoeffMemGradedPiece (pc : W → Set R) (wβ : Fin n → W) (w : W) (P : MvPolynomial (Fin n) R) : Prop :=
  ∀ d, P.coeff d ∈ pc (w - ∑ b, d b • wβ b)

theorem sum_mem_piece {pc : W → Set R} (hp : IsGradingBySubsets pc) {ι : Type*} (s : Finset ι) (f : ι → R) (l : W)
    (hf : ∀ i ∈ s, f i ∈ pc l) : (∑ i ∈ s, f i) ∈ pc l :=
  Finset.sum_induction f (· ∈ pc l) (fun a b ha hb => hp.2.2.2 l a b ha hb) (hp.2.1 l) hf

theorem isWeighted_of_coeffMemGradedPiece {pc : W → Set R} (wβ : Fin n → W) {w : W} {P : MvPolynomial (Fin n) R}
    (h : CoeffMemGradedPiece pc wβ w P) : IsHomogeneousOfWeight pc wβ w P :=
  fun d _ => ⟨w - ∑ b, d b • wβ b, h d, sub_add_cancel _ _⟩

theorem coeffMemGradedPiece_add {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) {w : W} {P Q : MvPolynomial (Fin n) R}
    (hP : CoeffMemGradedPiece pc wβ w P) (hQ : CoeffMemGradedPiece pc wβ w Q) : CoeffMemGradedPiece pc wβ w (P + Q) := fun d => by
  rw [MvPolynomial.coeff_add_apply]; exact hp.2.2.2 _ _ _ (hP d) (hQ d)

theorem coeffMemGradedPiece_zero {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) (w : W) :
    CoeffMemGradedPiece pc wβ w (0 : MvPolynomial (Fin n) R) := fun d => by
  rw [MvPolynomial.coeff_zero_apply]; exact hp.2.1 _

theorem coeffMemGradedPiece_C {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) {w : W} {x : R} (hx : x ∈ pc w) :
    CoeffMemGradedPiece pc wβ w (MvPolynomial.C x : MvPolynomial (Fin n) R) := fun d => by
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h; simpa using hx
  · exact hp.2.1 _

theorem coeffMemGradedPiece_mul {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) {a b : W} {P Q : MvPolynomial (Fin n) R}
    (hP : CoeffMemGradedPiece pc wβ a P) (hQ : CoeffMemGradedPiece pc wβ b Q) : CoeffMemGradedPiece pc wβ (a + b) (P * Q) := fun d => by
  rw [MvPolynomial.coeff_mul]
  refine sum_mem_piece hp _ _ _ (fun x hx => ?_)
  have hx' := (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
  have e : (a - ∑ c, x.1 c • wβ c) + (b - ∑ c, x.2 c • wβ c) = a + b - ∑ c, d c • wβ c := by
    rw [← hx']
    simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  rw [← e]
  exact hp.2.2.1 _ _ _ _ (hP x.1) (hQ x.2)

theorem coeffMemGradedPiece_one {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) :
    CoeffMemGradedPiece pc wβ 0 (1 : MvPolynomial (Fin n) R) := by
  rw [← MvPolynomial.C_1]; exact coeffMemGradedPiece_C hp wβ hp.1

theorem coeffMemGradedPiece_zero_pow {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) {P : MvPolynomial (Fin n) R}
    (hP : CoeffMemGradedPiece pc wβ 0 P) (k : ℕ) : CoeffMemGradedPiece pc wβ 0 (P ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact coeffMemGradedPiece_one hp wβ
  | succ k ih => rw [pow_succ]; simpa using coeffMemGradedPiece_mul hp wβ ih hP

theorem coeffMemGradedPiece_zero_prod {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) R) (hf : ∀ i ∈ s, CoeffMemGradedPiece pc wβ 0 (f i)) : CoeffMemGradedPiece pc wβ 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction f (CoeffMemGradedPiece pc wβ 0) (fun _ _ hP hQ => by simpa using coeffMemGradedPiece_mul hp wβ hP hQ)
    (coeffMemGradedPiece_one hp wβ) hf

theorem coeffMemGradedPiece_of_isWeighted {pc : W → Set R} (hp : IsGradingBySubsets pc) (wβ : Fin n → W) {w : W} {P : MvPolynomial (Fin n) R}
    (h : IsHomogeneousOfWeight pc wβ w P) : CoeffMemGradedPiece pc wβ w P := fun d => by
  by_cases hd : d ∈ P.support
  · obtain ⟨l, hl, e⟩ := h d hd
    rw [← e, add_sub_cancel_right]; exact hl
  · rw [MvPolynomial.notMem_support_iff.mp hd]; exact hp.2.1 _

theorem coeffMemGradedPiece_zero_weights_iff {pc : W → Set R} {w : W} {P : MvPolynomial (Fin n) R} :
    CoeffMemGradedPiece pc (0 : Fin n → W) w P ↔ ∀ d, P.coeff d ∈ pc w := by
  simp [CoeffMemGradedPiece]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedCoefficients
