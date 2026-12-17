import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.FaceDecomposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialFaces
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}
variable (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K)

def monomial (t : MonomialIndex r c d) : K := laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n

theorem monomial_add (s t : MonomialIndex r c d) : monomial e y W (s + t) = monomial e y W s * monomial e y W t := by
  unfold monomial
  rw [Prod.fst_add, Prod.snd_add, LogChartsNearGoodPoints.laurentMonomial_add,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

theorem monomial_zero : monomial e y W 0 = 1 := by simp [monomial, LogChartsNearGoodPoints.laurentMonomial_zero]

def monomialMonoidHom : Multiplicative (MonomialIndex r c d) →* K where
  toFun t := monomial e y W (Multiplicative.toAdd t)
  map_one' := monomial_zero e y W
  map_mul' s t := monomial_add e y W _ _

variable (k) in
def monomialAlgHom : AddMonoidAlgebra k (MonomialIndex r c d) →ₐ[k] K := AddMonoidAlgebra.lift k K (MonomialIndex r c d) (monomialMonoidHom e y W)

theorem monomialAlgHom_single (t : MonomialIndex r c d) (a : k) : monomialAlgHom k e y W (AddMonoidAlgebra.single t a) = algebraMap k K a * monomial e y W t := by
  rw [monomialAlgHom, AddMonoidAlgebra.lift_single, Algebra.smul_def]; rfl

theorem monomialAlgHom_eq_sum (x : AddMonoidAlgebra k (MonomialIndex r c d)) :
    monomialAlgHom k e y W x = ∑ t ∈ x.coeff.support, algebraMap k K (x.coeff t) * monomial e y W t := by
  rw [monomialAlgHom, AddMonoidAlgebra.lift_apply']; rfl

theorem monomialAlgHom_injective {Q : Set (k × (Fin r → ℤ))} (hL : LogMonomialsLinearIndependent (k := k) e Q y W) : Function.Injective (monomialAlgHom k e y W) := by
  intro x z hxz
  have hL' : Function.Injective (Finsupp.linearCombination k (monomial e y W)) := hL
  have h : ∀ x : AddMonoidAlgebra k (MonomialIndex r c d), monomialAlgHom k e y W x = Finsupp.linearCombination k (monomial e y W) x.coeff := fun x => by
    rw [monomialAlgHom, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply]; rfl
  rw [h, h] at hxz
  exact AddMonoidAlgebra.ext (hL' hxz)

variable {e y W} {Q F : Set (k × (Fin r → ℤ))}

theorem monomialTerm_mem_monoidTermAlgebra {q : k × (Fin r → ℤ)} (hq : q ∈ Q) : monomialTerm e q ∈ monoidTermAlgebra (vk := vk) e Q y W :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))

theorem y_mem_monoidTermAlgebra (i : Fin c) : y i ∈ monoidTermAlgebra (vk := vk) e Q y W := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem W_mem_monoidTermAlgebra (i : Fin d) : W i ∈ monoidTermAlgebra (vk := vk) e Q y W := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem prod_pow_mem_monoidTermAlgebra (α : (Fin c ⊕ Fin d) →₀ ℕ) : (α.prod fun i n => Sum.elim y W i ^ n) ∈ monoidTermAlgebra (vk := vk) e Q y W := by
  refine Subalgebra.prod_mem _ fun i _ => pow_mem ?_ _
  rcases i with i | i
  · exact y_mem_monoidTermAlgebra i
  · exact W_mem_monoidTermAlgebra i

theorem monomialAlgHom_single_eq_monomialTerm (q : k × (Fin r → ℤ)) : monomialAlgHom k e y W (AddMonoidAlgebra.single (q.2, 0) q.1) = monomialTerm e q := by
  rw [monomialAlgHom_single]; simp [monomial, monomialTerm, laurentMonomial]

theorem monomialAlgHom_single_inl (i : Fin c) : monomialAlgHom k e y W (AddMonoidAlgebra.single (0, Finsupp.single (Sum.inl i) 1) 1) = y i := by
  rw [monomialAlgHom_single]; simp [monomial, LogChartsNearGoodPoints.laurentMonomial_zero]

theorem monomialAlgHom_single_inr (i : Fin d) : monomialAlgHom k e y W (AddMonoidAlgebra.single (0, Finsupp.single (Sum.inr i) 1) 1) = W i := by
  rw [monomialAlgHom_single]; simp [monomial, LogChartsNearGoodPoints.laurentMonomial_zero]

theorem exists_monomialAlgHom_eq_of_mem (h : IsNonzeroFace vk Q F) {x : K} (hx : x ∈ monoidTermAlgebra (vk := vk) e Q y W) :
    ∃ ξ : AddMonoidAlgebra k (MonomialIndex r c d), CoeffsMemOutsideFace h.empty ξ ∧ monomialAlgHom k e y W ξ = x := by
  have h1 : (1 : k) ∈ coeffsOutsideFace h.empty (0 : Fin r → ℤ) := ⟨h.int 1 (by simp), Set.notMem_empty _⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨_, coeffsMemOutsideFace_single h.empty ⟨hq, Set.notMem_empty _⟩, monomialAlgHom_single_eq_monomialTerm q⟩
    · exact ⟨_, coeffsMemOutsideFace_single h.empty h1, monomialAlgHom_single_inl i⟩
    · exact ⟨_, coeffsMemOutsideFace_single h.empty h1, monomialAlgHom_single_inr i⟩
  | algebraMap a =>
    refine ⟨AddMonoidAlgebra.single 0 (a : k), coeffsMemOutsideFace_single h.empty ⟨h.int a a.2, Set.notMem_empty _⟩, ?_⟩
    rw [monomialAlgHom_single, monomial_zero, mul_one]; rfl
  | add x z _ _ ihx ihz =>
    obtain ⟨ξ, g1, g2⟩ := ihx
    obtain ⟨η, g3, g4⟩ := ihz
    exact ⟨ξ + η, coeffsMemOutsideFace_add _ g1 g3, by rw [map_add, g2, g4]⟩
  | mul x z _ _ ihx ihz =>
    obtain ⟨ξ, g1, g2⟩ := ihx
    obtain ⟨η, g3, g4⟩ := ihz
    exact ⟨ξ * η, coeffsMemOutsideFace_mul _ g1 g3, by rw [map_mul, g2, g4]⟩

variable (e y W) in
def faceIdeal (h : IsNonzeroFace vk Q F) : Ideal (monoidTermAlgebra (vk := vk) e Q y W) where
  carrier := {x | ∃ ξ : AddMonoidAlgebra k (MonomialIndex r c d), CoeffsMemOutsideFace h ξ ∧ monomialAlgHom k e y W ξ = (x : K)}
  zero_mem' := ⟨0, coeffsMemOutsideFace_zero h, map_zero _⟩
  add_mem' := by
    rintro a b ⟨ξ, g1, g2⟩ ⟨η, g3, g4⟩
    exact ⟨ξ + η, coeffsMemOutsideFace_add h g1 g3, by rw [map_add, g2, g4]; rfl⟩
  smul_mem' := by
    rintro a x ⟨ξ, g1, g2⟩
    obtain ⟨η, g3, g4⟩ := exists_monomialAlgHom_eq_of_mem h a.2
    exact ⟨ξ * η, coeffsMemOutsideFace_mul h g1 g3, by rw [map_mul, g2, g4, mul_comm]; rfl⟩

variable (vk e Q y W F) in
def termsOutsideFace : Set (monoidTermAlgebra (vk := vk) e Q y W) := {x | ∃ q ∈ Q, q ∉ F ∧ (x : K) = monomialTerm e q}

theorem faceIdeal_le_span_termsOutsideFace (h : IsNonzeroFace vk Q F) : faceIdeal e y W h ≤ Ideal.span (termsOutsideFace vk e y W Q F) := by
  rintro x ⟨ξ, g1, g2⟩
  have hx : x = ∑ t ∈ ξ.coeff.support, ((⟨monomialTerm e (ξ.coeff t, t.1), monomialTerm_mem_monoidTermAlgebra (g1 t).1⟩ : monoidTermAlgebra (vk := vk) e Q y W) *
      ⟨_, prod_pow_mem_monoidTermAlgebra t.2⟩) := by
    apply Subtype.ext
    rw [← g2, monomialAlgHom_eq_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [MulMemClass.coe_mul, monomial, ← mul_assoc]; rfl
  rw [hx]
  exact Ideal.sum_mem _ fun t _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, (g1 t).1, (g1 t).2, rfl⟩)

theorem exists_isPrime_monomialTerm_mem_iff_not_mem_face (hL : LogMonomialsLinearIndependent (k := k) e Q y W) (h : IsNonzeroFace vk Q F) (h1 : ((1 : k), (0 : Fin r → ℤ)) ∈ F)
    (hm : ∀ a ∈ F, ∀ b ∈ F, (a.1 * b.1, a.2 + b.2) ∈ F) :
    ∃ p : Ideal (monoidTermAlgebra (vk := vk) e Q y W), p.IsPrime ∧
      (∀ q (hq : q ∈ Q), (⟨monomialTerm e q, monomialTerm_mem_monoidTermAlgebra hq⟩ : monoidTermAlgebra (vk := vk) e Q y W) ∈ p ↔ q ∉ F) ∧
      (∀ i, (⟨y i, y_mem_monoidTermAlgebra i⟩ : monoidTermAlgebra (vk := vk) e Q y W) ∉ p) ∧ p ≤ Ideal.span (termsOutsideFace vk e y W Q F) := by
  have hinj := monomialAlgHom_injective e y W hL
  have hone : ∀ (α : (Fin c ⊕ Fin d) →₀ ℕ) (ξ : AddMonoidAlgebra k (MonomialIndex r c d)), CoeffsMemOutsideFace h ξ →
      ξ ≠ AddMonoidAlgebra.single (0, α) 1 := by
    rintro α ξ g1 rfl
    have := g1 (0, α)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
    exact this.2 h1
  refine ⟨faceIdeal e y W h, ⟨?_, ?_⟩, fun q hq => ⟨?_, fun hqF => ?_⟩, fun i => ?_, faceIdeal_le_span_termsOutsideFace h⟩
  · intro htop
    obtain ⟨ξ, g1, g2⟩ : (1 : monoidTermAlgebra (vk := vk) e Q y W) ∈ faceIdeal e y W h := by rw [htop]; trivial
    refine hone 0 ξ g1 (hinj ?_)
    rw [g2, monomialAlgHom_single, map_one, one_mul]
    exact (monomial_zero e y W).symm
  · intro a b hab
    obtain ⟨ξ, g1, g2⟩ := hab
    obtain ⟨α, a1, a2⟩ := exists_monomialAlgHom_eq_of_mem h a.2
    obtain ⟨β, b1, b2⟩ := exists_monomialAlgHom_eq_of_mem h b.2
    have : ξ = α * β := hinj (by rw [g2, map_mul, a2, b2]; rfl)
    subst this
    rcases coeffsMemOutsideFace_or_of_mul h hm a1 b1 g1 with g | g
    · exact Or.inl ⟨α, g, a2⟩
    · exact Or.inr ⟨β, g, b2⟩
  · rintro ⟨ξ, g1, g2⟩ hqF
    have : ξ = AddMonoidAlgebra.single (q.2, 0) q.1 := hinj (by rw [g2, monomialAlgHom_single_eq_monomialTerm])
    subst this
    have := g1 (q.2, 0)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
    exact this.2 hqF
  · exact ⟨_, coeffsMemOutsideFace_single h ⟨hq, hqF⟩, monomialAlgHom_single_eq_monomialTerm q⟩
  · rintro ⟨ξ, g1, g2⟩
    exact hone _ ξ g1 (hinj (by rw [g2, monomialAlgHom_single_inl]))

theorem isNonzeroFace_of_isPolytopeMonoid (hQ : IsPolytopeMonoid vk Q) (hface : ∀ a ∈ Q, ∀ b ∈ Q, (a.1 * b.1, a.2 + b.2) ∈ F → a ∈ F) :
    IsNonzeroFace vk Q {q | q ∈ F ∧ q.1 ≠ 0} := by
  obtain ⟨m, t, -, rfl⟩ := hQ
  refine ⟨fun u hu => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hu, fun a => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.zero_mem_polytopeMonoid a, fun a ha b hb => Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ha hb,
    fun q hq => hq.2, fun a ha b hb hab => ⟨hface a ha b hb hab.1, fun h0 => hab.2 (by simp [h0])⟩⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialFaces
