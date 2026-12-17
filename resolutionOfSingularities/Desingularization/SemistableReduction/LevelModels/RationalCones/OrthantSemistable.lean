import Desingularization.SemistableReduction.LevelModels.RationalCones.MonomialUnit
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

theorem addSubmonoid_fg_of_mem_iff_nonneg {r : ℕ} (f : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (Q' : AddSubmonoid (Fin r → ℤ))
    (hQ' : ∀ a, a ∈ Q' ↔ ∀ i, 0 ≤ f a i) : Q'.FG := by
  classical
  refine (AddSubmonoid.fg_iff _).2 ⟨Set.range (fun i => f.symm (Pi.single i 1)),
    le_antisymm ?_ ?_, Set.finite_range _⟩
  · rw [AddSubmonoid.closure_le]; intro x hx
    obtain ⟨i, rfl⟩ := hx
    rw [SetLike.mem_coe, hQ']; intro l; by_cases h : l = i <;> simp [h]
  · intro a ha
    rw [hQ'] at ha
    have : a = ∑ i, (f a i).toNat • f.symm (Pi.single i 1) := by
      apply f.injective; rw [map_sum]; simp only [map_nsmul, AddEquiv.apply_symm_apply]
      conv_lhs => rw [← Finset.univ_sum_single (f a)]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext l; by_cases h : l = i <;> simp [h, Int.toNat_of_nonneg (ha i)]
    rw [this]
    exact AddSubmonoid.sum_mem _ fun i _ => AddSubmonoid.nsmul_mem _
      (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

theorem mem_of_nsmul_mem_of_mem_iff_nonneg {r : ℕ} (f : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (Q' : AddSubmonoid (Fin r → ℤ))
    (hQ' : ∀ a, a ∈ Q' ↔ ∀ i, 0 ≤ f a i) : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q' := by
  intro a n hn h
  rw [hQ'] at h ⊢; intro i
  have := h i; rw [map_nsmul] at this
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hn : (0:ℤ) < n)

theorem isUnitIn_mul_of_isUnitIn {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x y : K}
    (hx : Desingularization.LogRegularModels.IsUnitIn S x) (hy : Desingularization.LogRegularModels.IsUnitIn S y) : Desingularization.LogRegularModels.IsUnitIn S (x * y) :=
  ⟨S.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact S.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_of_mul_left {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x y : K}
    (hx : x ∈ S) (hy : y ∈ S) (h : Desingularization.LogRegularModels.IsUnitIn S (x * y)) : Desingularization.LogRegularModels.IsUnitIn S x := by
  refine ⟨hx, left_ne_zero_of_mul h.2.1, ?_⟩
  have : x⁻¹ = y * (x * y)⁻¹ := by
    have hx0 := left_ne_zero_of_mul h.2.1; have hy0 := right_ne_zero_of_mul h.2.1
    field_simp
  rw [this]; exact S.mul_mem hy h.2.2

theorem le_of_mem_spec_of_subalgebra {k K : Type u} [Field k] [Field K] [Algebra k K] {A S : Subalgebra k K}
    (hS : S ∈ Desingularization.LogRegularModels.spec A) : A ≤ S := by
  obtain ⟨p, _, rfl⟩ := hS
  intro x hx; exact Algebra.subset_adjoin (Or.inl hx)

theorem laurentMonomial_add_eq_mul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  show ((monomialUnit e (a + b) : Kˣ) : K) = _; rw [monomialUnit_add]; rfl

theorem laurentMonomial_zero {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by
  show ((monomialUnit e 0 : Kˣ) : K) = _; rw [monomialUnit_zero]; rfl

theorem isSemistableAt_adjoin_laurentMonomial_of_orthant {k K : Type u} [Field k] [Field K] [Algebra k K]
    (hCS : LogChartSaturatedExtension k) (hCG : LogChartPointHasLogCoord k) (hUnitMonomialExpMemFaceGroup : UnitMonomialExponentMemUnitFaceGroup k)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q Q' : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ) (hA : IsEtaleLogChart π A e Q y W a₀)
    (f : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (hQ' : ∀ a, a ∈ Q' ↔ ∀ i, 0 ≤ f a i) (hQQ : Q ≤ Q')
    (ϖ u : K) (a₁ : Fin r → ℤ) (hu : Desingularization.LogRegularModels.IsUnitIn A u) (hϖ : ϖ = u * laurentMonomial e a₁) (ha₁ : f a₁ = fun _ => 1)
    (hrad : ∀ R ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A : Set K) ∪ {g | ∃ a ∈ Q', g = laurentMonomial e a})),
      Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R {ϖ}) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀}) :
    ∀ S ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A : Set K) ∪ {g | ∃ a ∈ Q', g = laurentMonomial e a})), IsSemistableAt ϖ S := by
  intro S hS
  have hLC := (hCS K π (fun R => Desingularization.LogRegularModels.spanIn R {ϖ}) A r c d e Q Q' y W a₀ hA hQQ (addSubmonoid_fg_of_mem_iff_nonneg f Q' hQ')
    (mem_of_nsmul_mem_of_mem_iff_nonneg f Q' hQ') hrad).2
  obtain ⟨C, φ, hφs, hCQ, hker, hunit, -⟩ := hCG K (fun R => Desingularization.LogRegularModels.spanIn R {ϖ}) _ r c d e Q' y W a₀ hLC S hS
  have hAS := le_of_mem_spec_of_subalgebra hS
  have hmQ : ∀ a ∈ Q', laurentMonomial e a ∈ S := fun a ha => hAS (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
  have hAA : ∀ x ∈ A, x ∈ S := fun x hx => hAS (Algebra.subset_adjoin (Or.inl hx))
  have hEI' := hUnitMonomialExpMemFaceGroup K (fun R => Desingularization.LogRegularModels.spanIn R {ϖ}) _ r c d e Q' y W a₀ hLC S hS
  let ψ : (Fin r → ℤ) →+ (Fin C.r → ℤ) := φ.comp f.symm.toAddMonoidHom
  have hψ : ∀ b, ψ b = φ (f.symm b) := fun b => rfl
  have hpos : ∀ b : Fin r → ℤ, (∀ i, 0 ≤ b i) ↔ f.symm b ∈ Q' := fun b => by rw [hQ']; simp
  have hsh : ∀ b b', (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ b' i) → ψ b + ψ b' = 0 → ψ b = 0 := by
    intro b b' hb hb' h
    rw [hpos] at hb hb'
    rw [hψ, hker _ hb]
    have h2 : φ (f.symm b + f.symm b') = 0 := by rw [map_add]; exact h
    have := (hker _ (Q'.add_mem hb hb')).1 h2
    rw [laurentMonomial_add_eq_mul] at this
    exact isUnitIn_of_mul_left (hmQ _ hb) (hmQ _ hb') this
  have hk : ∀ b, ψ b = 0 → b ∈ AddSubgroup.closure {b' | (∀ i, 0 ≤ b' i) ∧ ψ b' = 0} := by
    intro b hb
    have hu0 : Desingularization.LogRegularModels.IsUnitIn S (laurentMonomial e (f.symm b)) := by
      have := hunit (f.symm b); rwa [← hψ, hb, laurentMonomial_zero, div_one] at this
    have hc := hEI' _ hu0
    have hle : AddSubgroup.map f.toAddMonoidHom (AddSubgroup.closure {b | b ∈ Q' ∧ Desingularization.LogRegularModels.IsUnitIn S (laurentMonomial e b)}) ≤
        AddSubgroup.closure {b' | (∀ i, 0 ≤ b' i) ∧ ψ b' = 0} := by
      rw [AddMonoidHom.map_closure]; apply AddSubgroup.closure_mono
      rintro _ ⟨a, ⟨ha, hua⟩, rfl⟩
      refine ⟨(hQ' a).1 ha, ?_⟩
      show φ (f.symm (f a)) = 0; rw [AddEquiv.symm_apply_apply]; exact (hker a ha).2 hua
    exact hle ⟨f.symm b, hc, by simp⟩
  obtain ⟨g, hg1, hg2⟩ := exists_addEquiv_range_nonneg_iff_nonneg ψ (fun x => by
    obtain ⟨a, ha⟩ := hφs x; exact ⟨f a, by rw [hψ, AddEquiv.symm_apply_apply, ha]⟩) hk hsh
  refine ⟨reindexLogCoord C g, fun a => ?_, ?_⟩
  · have := hg1 (g.symm a)
    have e1 : g (g.symm a) = a := g.apply_symm_apply a
    rw [e1] at this
    refine (mem_reindexLogCoord_monoid_iff C g a).trans ?_
    rw [hCQ, AddSubmonoid.mem_map]; refine Iff.trans ?_ this
    constructor
    · rintro ⟨x, hx, hxe⟩; exact ⟨f x, (hQ' x).1 hx, by rw [hψ, AddEquiv.symm_apply_apply]; exact hxe⟩
    · rintro ⟨b, hb, hbe⟩; exact ⟨f.symm b, (hpos b).1 hb, hbe⟩
  · have hprod : (∏ i, ((reindexLogCoord C g).e i : K)) = laurentMonomial C.e (φ a₁) := by
      have h1 : (∏ i, ((reindexLogCoord C g).e i : K)) = laurentMonomial (reindexLogCoord C g).e (fun _ => 1) := by simp [laurentMonomial]
      rw [h1]; refine (laurentMonomial_reindexLogCoord_monomialBase C g (fun _ => 1)).trans (congrArg _ ?_)
      rw [← hg2, AddEquiv.symm_apply_apply, hψ, ← ha₁, AddEquiv.symm_apply_apply]
    rw [hprod]
    have hw : ∀ z : K, ϖ * z = u * (laurentMonomial e a₁ * z) := fun z => by rw [hϖ, mul_assoc]
    rw [hw]
    exact isUnitIn_mul_of_isUnitIn ⟨hAA _ hu.1, hu.2.1, hAA _ hu.2.2⟩ (by simpa [div_eq_mul_inv] using hunit a₁)

end Desingularization.SemistableReduction.LevelSubrings
