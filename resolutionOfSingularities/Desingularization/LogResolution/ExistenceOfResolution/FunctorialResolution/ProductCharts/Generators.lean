import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.Generators
open MvPolynomial

universe u

section

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValue {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] {ι : Fin n → Type u}
    (g : ∀ i, ι i → A i) : Unit ⊕ Fin n ⊕ (Σ i, ι i) → (∀ i, A i)
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => Pi.single i 1
  | Sum.inr (Sum.inr ⟨i, j⟩) => Pi.single i (g i j)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.single_mem_adjoin {n : ℕ} {A : Fin n → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (A i)]
    {ι : Fin n → Type u} (g : ∀ i, ι i → A i) (S : Set (∀ i, A i)) (hS : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValue A g) ⊆ S)
    (i : Fin n) (y : A i) (hy : y ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Set.range (g i))) :
    Pi.single i y ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin (hS ⟨Sum.inr (Sum.inr ⟨i, j⟩), rfl⟩)
  | algebraMap r =>
    have he : (Pi.single i 1 : ∀ i, A i) ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S :=
      Algebra.subset_adjoin (hS ⟨Sum.inr (Sum.inl i), rfl⟩)
    have h : (Pi.single i (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (A i) r) : ∀ i, A i) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (∀ i, A i) r * Pi.single i 1 := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [h]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ r) he
  | add x y _ _ hx hy => rw [Pi.single_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [Pi.single_mul]; exact Subalgebra.mul_mem _ hx hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.adjoin_eq_top_of_generators {n : ℕ} {A : Fin n → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (A i)]
    {ι : Fin n → Type u} (g : ∀ i, ι i → A i)
    (hg : ∀ i, Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Set.range (g i)) = ⊤) (S : Set (∀ i, A i))
    (hS : Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValue A g) ⊆ S) : Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← Finset.univ_sum_single x]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.single_mem_adjoin g S hS i (x i) (by rw [hg i]; trivial)

end

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] {ι : Fin n → Type u}
    (g : ∀ i, ι i → A i) {R : ℕ} (eqv : Unit ⊕ Fin n ⊕ (Σ i, ι i) ≃ Fin R) (t s : ∀ i, A i) :
    Fin R ⊕ Fin 2 → (∀ i, A i) :=
  Sum.elim (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValue A g ∘ eqv.symm) ![t, s]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.aeval_eq_zero_of_mem_relation {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (A i)]
    {ι : Fin n → Type u} (g : ∀ i, ι i → A i) {R : ℕ} (eqv : Unit ⊕ Fin n ⊕ (Σ i, ι i) ≃ Fin R)
    (t s : ∀ i, A i) (hts : ∀ i, t i * s i = (p : A i)) :
    ∀ a ∈ Ideal.span {X (Sum.inr 0) * X (Sum.inr 1) - C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)},
      aeval (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues A g eqv t s) a = 0 := by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [map_mul]
  apply mul_eq_zero_of_right
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_C, map_natCast]
  funext i
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues, hts i]

end

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_surjection_from_semistable_algebra {n : ℕ} (A : Fin n → Type u) [∀ i, CommRing (A i)]
    [∀ i, Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (A i)] [∀ i, Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (A i)]
    (t s : ∀ i, A i) (hts : ∀ i, t i * s i = (p : A i)) :
    ∃ (R : ℕ) (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] (∀ i, A i)), Function.Surjective φ ∧
      φ (Ideal.Quotient.mk _ (X (Sum.inr 0))) = t ∧ φ (Ideal.Quotient.mk _ (X (Sum.inr 1))) = s ∧
      (∃ d : Fin R, φ (Ideal.Quotient.mk _ (X (Sum.inl d))) = 0) ∧
      ∃ e : Fin n → Fin R, ∀ i, φ (Ideal.Quotient.mk _ (X (Sum.inl (e i)))) = Pi.single i 1 := by
  have hfg : ∀ i, ∃ fs : Finset (A i), Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (fs : Set (A i)) = ⊤ :=
    fun i => (Algebra.FiniteType.out (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (A := A i))
  choose fs hfs using hfg
  let ι : Fin n → Type u := fun i => (fs i : Set (A i))
  let g : ∀ i, ι i → A i := fun i x => x.1
  have hg : ∀ i, Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Set.range (g i)) = ⊤ := by
    intro i; rw [← hfs i]; congr 1; exact Subtype.range_coe
  let eqv := Fintype.equivFin (Unit ⊕ Fin n ⊕ (Σ i, ι i))
  let ψ := aeval (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues A g eqv t s)
  let φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p _ →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p] (∀ i, A i) := Ideal.Quotient.liftₐ _ ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.aeval_eq_zero_of_mem_relation A g eqv t s hts)
  have hφ : ∀ a, φ (Ideal.Quotient.mk _ a) = ψ a := fun a => rfl
  refine ⟨_, φ, ?_, ?_, ?_, ⟨eqv (Sum.inl ()), ?_⟩, ⟨fun i => eqv (Sum.inr (Sum.inl i)), fun i => ?_⟩⟩
  · intro y
    have htop : Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues A g eqv t s)) = ⊤ := by
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.adjoin_eq_top_of_generators g hg
      rintro _ ⟨k, rfl⟩
      exact ⟨Sum.inl (eqv k), by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues]⟩
    have hy : y ∈ Algebra.adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues A g eqv t s)) := by rw [htop]; trivial
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨a, ha⟩ := hy
    exact ⟨Ideal.Quotient.mk _ a, ha⟩
  · rw [hφ]; simp [ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues]
  · rw [hφ]; simp [ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues]
  · rw [hφ]; simp [ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValue]
  · rw [hφ]; simp [ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValues, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.generatorValue]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.Generators
