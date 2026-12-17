import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralElementsInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

theorem exists_isHomogeneous_aeval_eq_pow_mul {N : ℕ} {s : Fin (N + 1) → KY} {a : Fin (N + 1)} (hs : s a ≠ 0) {G : KY}
    (hG : G ∈ projectiveChart (k := Λ) s a) : ∃ D, ∀ d ≥ D, ∃ P : MvPolynomial (Fin (N + 1)) Λ,
      P.IsHomogeneous d ∧ MvPolynomial.aeval s P = s a ^ d * G := by
  unfold projectiveChart at hG
  induction hG using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨1, fun d hd => ⟨MvPolynomial.X i * MvPolynomial.X a ^ (d - 1), ?_, ?_⟩⟩
    · have := (MvPolynomial.isHomogeneous_X Λ i).mul ((MvPolynomial.isHomogeneous_X Λ a).pow (d - 1))
      convert this using 1; omega
    · simp only [map_mul, map_pow, MvPolynomial.aeval_X]
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; field_simp
  | algebraMap r =>
    refine ⟨0, fun d _ => ⟨MvPolynomial.C r * MvPolynomial.X a ^ d, ?_, ?_⟩⟩
    · have := (MvPolynomial.isHomogeneous_C (Fin (N + 1)) r).mul ((MvPolynomial.isHomogeneous_X Λ a).pow d)
      simpa using this
    · simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]; ring
  | add x y _ _ hx hy =>
    obtain ⟨D1, h1⟩ := hx; obtain ⟨D2, h2⟩ := hy
    refine ⟨max D1 D2, fun d hd => ?_⟩
    obtain ⟨P1, hP1, e1⟩ := h1 d (le_of_max_le_left hd)
    obtain ⟨P2, hP2, e2⟩ := h2 d (le_of_max_le_right hd)
    exact ⟨P1 + P2, hP1.add hP2, by rw [map_add, e1, e2, mul_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨D1, h1⟩ := hx; obtain ⟨D2, h2⟩ := hy
    refine ⟨D1 + D2, fun d hd => ?_⟩
    obtain ⟨P1, hP1, e1⟩ := h1 D1 le_rfl
    obtain ⟨P2, hP2, e2⟩ := h2 (d - D1) (by omega)
    refine ⟨P1 * P2, ?_, ?_⟩
    · have := hP1.mul hP2; convert this using 1; omega
    · rw [map_mul, e1, e2, show s a ^ d = s a ^ D1 * s a ^ (d - D1) by rw [← pow_add]; congr 1; omega]
      ring

theorem exists_forall_isHomogeneous_aeval_eq_pow_mul {N : ℕ} {s : Fin (N + 1) → KY} {a : Fin (N + 1)} (hs : s a ≠ 0) {c : ℕ} (G : Fin c → KY)
    (hG : ∀ i, G i ∈ projectiveChart (k := Λ) s a) : ∃ d, ∃ P : Fin c → MvPolynomial (Fin (N + 1)) Λ,
      ∀ i, (P i).IsHomogeneous d ∧ MvPolynomial.aeval s (P i) = s a ^ d * G i := by
  choose D hD using fun i => exists_isHomogeneous_aeval_eq_pow_mul (Λ := Λ) hs (hG i)
  refine ⟨Finset.univ.sup D, ?_⟩
  choose P hP using fun i => hD i (Finset.univ.sup D) (Finset.le_sup (Finset.mem_univ i))
  exact ⟨P, hP⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {Λ : Type u} [CommRing Λ] {K KY : Type u} [Field K] [Algebra Λ K] [Field KY] [Algebra Λ KY]

theorem aeval_div_pow_eq_div_pow_mul_of_aeval_eq {N : ℕ} {s : Fin (N + 1) → KY} (hs : ∀ b, s b ≠ 0) {a : Fin (N + 1)} {d : ℕ}
    {P : MvPolynomial (Fin (N + 1)) Λ} {G : KY} (hP : MvPolynomial.aeval s P = s a ^ d * G) (b : Fin (N + 1)) :
    MvPolynomial.aeval s P / s b ^ d = (s a / s b) ^ d * G := by
  rw [hP, div_pow]; field_simp [hs b]

theorem formIdeal_eq_spanIn_singleton {N : ℕ} {s : Fin (N + 1) → KY} (hs : ∀ b, s b ≠ 0) {a : Fin (N + 1)} {d : ℕ}
    {P : MvPolynomial (Fin (N + 1)) Λ} {G : KY} (hP : MvPolynomial.aeval s P = s a ^ d * G)
    (R : Subalgebra Λ KY) (hR : ∀ c, s c / s a ∈ R) : formIdeal s d P R = spanIn R {G} := by
  unfold formIdeal spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro x ⟨b, hb, rfl⟩
    rw [aeval_div_pow_eq_div_pow_mul_of_aeval_eq hs hP b, SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨(s a / s b) ^ d, R.pow_mem (hb a) d⟩, rfl⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    apply Submodule.subset_span
    refine ⟨a, hR, ?_⟩
    rw [aeval_div_pow_eq_div_pow_mul_of_aeval_eq hs hP a, div_self (hs a), one_pow, one_mul]

theorem exists_apply_eq_zero_of_mem_spanIn {η : Subalgebra Λ KY} (ρ : η →ₐ[Λ] K) {T : Set KY}
    (hT : ∀ y ∈ T, ∃ hy : y ∈ η, ρ ⟨y, hy⟩ = 0) {x : KY} (hx : x ∈ spanIn η T) :
    ∃ hx : x ∈ η, ρ ⟨x, hx⟩ = 0 := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT y hy
  | zero => exact ⟨η.zero_mem, by rw [show (⟨0, η.zero_mem⟩ : η) = 0 from rfl, map_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨hy1, hy2⟩ := hy; obtain ⟨hz1, hz2⟩ := hz
    refine ⟨η.add_mem hy1 hz1, ?_⟩
    have : (⟨y + z, η.add_mem hy1 hz1⟩ : η) = ⟨y, hy1⟩ + ⟨z, hz1⟩ := rfl
    rw [this, map_add, hy2, hz2, add_zero]
  | smul r y _ hy =>
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨η.mul_mem r.2 hy1, ?_⟩
    have : (⟨r • y, η.mul_mem r.2 hy1⟩ : η) = r * ⟨y, hy1⟩ := rfl
    rw [this, map_mul, hy2, mul_zero]

theorem apply_eq_zero_of_mem_formIdeal {N : ℕ} {s : Fin (N + 1) → KY} (hs : ∀ b, s b ≠ 0) {a : Fin (N + 1)} {d : ℕ}
    {P : MvPolynomial (Fin (N + 1)) Λ} {G : KY} (hP : MvPolynomial.aeval s P = s a ^ d * G)
    {η : Subalgebra Λ KY} (ρ : η →ₐ[Λ] K) (hG : G ∈ η) (hρG : ρ ⟨G, hG⟩ = 0) (x : η)
    (hx : (x : KY) ∈ formIdeal s d P η) : ρ x = 0 := by
  have hT : ∀ y ∈ {g | ∃ b, (∀ c, s c / s b ∈ η) ∧ g = MvPolynomial.aeval s P / s b ^ d},
      ∃ hy : y ∈ η, ρ ⟨y, hy⟩ = 0 := by
    rintro y ⟨b, hb, rfl⟩
    have hm : (s a / s b) ^ d ∈ η := η.pow_mem (hb a) d
    rw [aeval_div_pow_eq_div_pow_mul_of_aeval_eq hs hP b]
    refine ⟨η.mul_mem hm hG, ?_⟩
    have : (⟨(s a / s b) ^ d * G, η.mul_mem hm hG⟩ : η) = ⟨_, hm⟩ * ⟨G, hG⟩ := rfl
    rw [this, map_mul, hρG, mul_zero]
  obtain ⟨hx1, h⟩ := exists_apply_eq_zero_of_mem_spanIn ρ hT hx
  exact h

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {Λ : Type u} [CommRing Λ] {K KY : Type u} [Field K] [Algebra Λ K] [Field KY] [Algebra Λ KY]

theorem spanIn_iUnion_unit_mul_eq_image_span (RY : Subalgebra Λ KY) {c : ℕ} (g h : Fin c → RY) (hh : ∀ i, IsUnit (h i)) (Ii : Fin c → Set KY)
    (hI : ∀ i, Ii i = spanIn RY {((h i * g i : RY) : KY)}) :
    spanIn RY (⋃ i, Ii i) = ((↑) : RY → KY) '' (Ideal.span (Set.range g) : Set RY) := by
  have e1 : Submodule.span RY (⋃ i, Ii i) = Submodule.span RY (Set.range (((↑) : RY → KY) ∘ g)) := by
    rw [Submodule.span_iUnion, ← Set.iUnion_singleton_eq_range, Submodule.span_iUnion]
    congr 1; funext i
    rw [hI i, spanIn, Submodule.span_eq]
    have : ((h i * g i : RY) : KY) = h i • ((g i : RY) : KY) := rfl
    rw [this, Submodule.span_singleton_smul_eq (hh i)]; rfl
  unfold spanIn
  rw [e1, Set.range_comp]
  have : ((↑) : RY → KY) '' Set.range g = (Algebra.linearMap RY KY) '' Set.range g := rfl
  rw [this, Submodule.span_image, Submodule.map_coe]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
