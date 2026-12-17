import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealStability
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeChart
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.HomogeneousLocalizationAway
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.Modification
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.BoundaryComponentDvr
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCover
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullFrameHypotheses
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullCubeLocalization
open scoped Pointwise
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

universe u
variable (k : Type u) [Field k]

def FittingIdealTorusInvariant : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (D : ℕ), IsPBasisWithDualDerivations K s δ D → ∀ {j : ℕ} (F : TorusVarietyWithBoundary k K j), F.G.IsHomogeneousIdeal F.X (jacobianIdeal δ D)

def FittingIdealIndependentOfPresentation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (D : ℕ), IsPBasisWithDualDerivations K s δ D → ∀ (q q' : ℕ) (θ : Fin q → K) (θ' : Fin q' → K),
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ')) →
  ∀ R ∈ spec (Algebra.adjoin k (Set.range θ)), R ∈ spec (Algebra.adjoin k (Set.range θ')) →
    jacobianMinors δ θ' D ⊆ spanIn R (jacobianMinors δ θ D)

variable {k} [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mul_mem_spanIn {R : Subalgebra k L} {S : Set L} {r x : L} (hr : r ∈ R) (hx : x ∈ S) : r * x ∈ spanIn R S := by
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ (Submodule.subset_span hx)
  exact this

theorem div_mem_of_mem_spanIn {R P : Subalgebra k L} (hRP : R ≤ P) {T : Set L} {d : L} (hT : ∀ y ∈ T, y / d ∈ P) :
    ∀ y ∈ spanIn R T, y / d ∈ P := by
  intro y hy
  unfold spanIn at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact P.mul_mem (hRP r.2) hx

theorem map_div_mem_of_mem_spanIn (i : K →ₐ[k] L) {R : Subalgebra k K} {P : Subalgebra k L} (hRP : ∀ r ∈ R, i r ∈ P) {T : Set K}
    {d : L} (hT : ∀ y ∈ T, i y / d ∈ P) : ∀ y ∈ spanIn R T, i y / d ∈ P := by
  intro y hy
  unfold spanIn at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hT x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_div]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_div_assoc]; exact P.mul_mem (hRP r r.2) hx

theorem map_div_mul_mem_of_mem_mulIdeal (i : K →ₐ[k] L) {R : Subalgebra k K} {P : Subalgebra k L} (hRP : ∀ r ∈ R, i r ∈ P)
    {I J : IdealSheaf k K} {d₁ d₂ : L} (hI : ∀ x ∈ I R, i x / d₁ ∈ P) (hJ : ∀ z ∈ J R, i z / d₂ ∈ P) :
    ∀ y ∈ mulIdeal I J R, i y / (d₁ * d₂) ∈ P := by
  apply map_div_mem_of_mem_spanIn i hRP
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [map_mul, ← div_mul_div_comm]; exact P.mul_mem (hI a ha) (hJ b hb)

theorem map_div_pow_mem_of_mem_powIdeal (i : K →ₐ[k] L) {R : Subalgebra k K} {P : Subalgebra k L} (hRP : ∀ r ∈ R, i r ∈ P)
    {I : IdealSheaf k K} {d : L} (hI : ∀ x ∈ I R, i x / d ∈ P) : ∀ n, ∀ y ∈ powIdeal I n R, i y / d ^ n ∈ P := by
  intro n
  induction n with
  | zero =>
    intro y hy
    change y ∈ ((Submodule.span R (I R)) ^ 0 : Submodule R K) at hy
    rw [pow_zero] at hy
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hy
    rw [pow_zero, div_one]; exact hRP _ r.2
  | succ n ih =>
    intro y hy
    change y ∈ ((Submodule.span R (I R)) ^ (n + 1) : Submodule R K) at hy
    rw [pow_succ] at hy
    refine Submodule.mul_induction_on (C := fun y => i y / d ^ (n + 1) ∈ P) hy ?_ ?_
    · intro m hm m' hm'
      rw [map_mul, pow_succ, ← div_mul_div_comm]
      exact P.mul_mem (ih m hm) (map_div_mem_of_mem_spanIn i hRP hI m' hm')
    · intro a b ha hb; rw [map_add, add_div]; exact add_mem ha hb

theorem map_mem_spanIn_image (i : K →ₐ[k] L) {R₀ : Subalgebra k K} {R : Subalgebra k L} (hRP : ∀ r ∈ R₀, i r ∈ R)
    {T : Set K} : ∀ y ∈ spanIn R₀ T, i y ∈ spanIn R (i '' T) := by
  intro y hy
  unfold spanIn at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact mem_spanIn_of_mem ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact (Submodule.span R (i '' T)).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (Submodule.span R (i '' T)).add_mem hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact (Submodule.span R (i '' T)).smul_mem (⟨i r, hRP r r.2⟩ : R) hx

theorem div_self_mem (P : Subalgebra k L) (x : L) : x / x ∈ P := by
  by_cases h : x = 0
  · rw [h, div_zero]; exact zero_mem P
  · rw [div_self h]; exact one_mem P

theorem exists_sumEquiv_inl_eq_of_card_eq {l D : ℕ} {α : Type} [Fintype α] [DecidableEq α] (hc : Fintype.card α = l + D)
    (C : Fin l → α) (hC : Function.Injective C) : ∃ σ : Fin l ⊕ Fin D ≃ α, ∀ a, σ (Sum.inl a) = C a := by
  classical
  let e1 : Fin l ≃ Set.range C := Equiv.ofInjective C hC
  have hcard : Fintype.card ((Set.range C)ᶜ : Set α) = D := by
    rw [Fintype.card_compl_set, Set.card_range_of_injective hC, Fintype.card_fin, hc]; omega
  let e2 : Fin D ≃ ((Set.range C)ᶜ : Set α) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (Set.range C)), fun a => ?_⟩
  simp [e1, Equiv.Set.sumCompl_apply_inl]

end

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isHomogeneous_prod {j : ℕ} (G : TorusGrading k K j) {ι : Type*} (s : Finset ι) (h : ι → K) (hh : ∀ a ∈ s, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (h a)) :
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (∏ a ∈ s, h a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by rw [Finset.prod_empty]; exact G.one⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨l1, h1⟩ := hh a (Finset.mem_insert_self a s)
    obtain ⟨l2, h2⟩ := ih fun b hb => hh b (Finset.mem_insert_of_mem hb)
    exact ⟨l1 + l2, G.mul _ _ _ _ h1 h2⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (h : ι → K) (hh : ∀ a ∈ s, IsUnitIn R (h a)) :
    IsUnitIn R (∏ a ∈ s, h a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.prod_empty]; exact one_mem R, by simp, by simp [one_mem R]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨m1, n1, i1⟩ := hh a (Finset.mem_insert_self a s)
    obtain ⟨m2, n2, i2⟩ := ih fun b hb => hh b (Finset.mem_insert_of_mem hb)
    exact ⟨R.mul_mem m1 m2, mul_ne_zero n1 n2, by rw [mul_inv]; exact R.mul_mem i1 i2⟩

theorem isUnitIn_of_isUnitIn_prod {R : Subalgebra k K} {ι : Type*} [DecidableEq ι] (s : Finset ι) (h : ι → K) (hR : ∀ a ∈ s, h a ∈ R)
    (hu : IsUnitIn R (∏ a ∈ s, h a)) {a : ι} (ha : a ∈ s) : IsUnitIn R (h a) := by
  have e := (Finset.mul_prod_erase s h ha).symm
  have hrest : (∏ b ∈ s.erase a, h b) ∈ R := R.prod_mem fun b hb => hR b (Finset.mem_of_mem_erase hb)
  have h0 : h a ≠ 0 := fun h0 => hu.2.1 (by rw [e, h0, zero_mul])
  refine ⟨hR a ha, h0, ?_⟩
  have hr0 : (∏ b ∈ s.erase a, h b) ≠ 0 := fun h1 => hu.2.1 (by rw [e, h1, mul_zero])
  have : (h a)⁻¹ = (∏ b ∈ s.erase a, h b) * (∏ a ∈ s, h a)⁻¹ := by
    rw [e]; field_simp
  rw [this]; exact R.mul_mem hrest hu.2.2

theorem exists_isAffineChart_mem_spec (L : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) (D : ℕ) {R₀ : Subalgebra k B.K} (hR₀ : R₀ ∈ B.space) :
    ∃ (q : ℕ) (θ : Fin q → B.K) (ϖ : B.K), D ≤ q ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) ∧
      spec (Algebra.adjoin k (Set.range θ)) ⊆ B.space ∧ (∀ a, ∃ w, θ a ∈ B.F.G.pc w) ∧ (∃ w, ϖ ∈ B.F.G.pc w) ∧
      ϖ ∈ Algebra.adjoin k (Set.range θ) ∧ ϖ ≠ 0 ∧
      (∀ R' ∈ spec (Algebra.adjoin k (Set.range θ)), B.F.π R' = spanIn R' {ϖ}) ∧
      R₀ ∈ spec (Algebra.adjoin k (Set.range θ)) := by
  classical
  obtain ⟨A₀, hA₀c, hA₀i, hR₀A₀, hA₀X⟩ := B.F.inv R₀ hR₀
  obtain ⟨S, hSf, hgen, hShom, hSnz, hSne⟩ := L.idls.inv_fin B.F.idl B.F.πinv hA₀c hA₀i hA₀X
  have hR₀l : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R₀ := (L.base.spec_iff.1 hR₀A₀).1
  obtain ⟨g₀, hg₀⟩ := B.pp R₀ hR₀
  have hπR₀ := hgen.2 R₀ hR₀A₀
  obtain ⟨f₀, hf₀⟩ := hSne
  have hg₀0 : g₀ ≠ 0 := by
    rintro rfl
    have : f₀ ∈ spanIn R₀ {(0 : B.K)} := by rw [← hg₀, hπR₀]; exact mem_spanIn_of_mem hf₀
    obtain ⟨r, -, hr⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 this
    exact hSnz f₀ hf₀ (by rw [hr, mul_zero])
  obtain ⟨ϖ, hϖS, hϖ0, hϖ⟩ := L.base.gen_of_princ hR₀l hg₀0 (hπR₀.symm.trans hg₀)
  have hden : ∀ s ∈ hSf.toFinset, ∃ h, h ∈ A₀ ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous B.F.G h ∧ IsUnitIn R₀ h ∧ h * s ∈ spanIn A₀ {ϖ} := by
    intro s hs
    have hs' : s ∈ spanIn R₀ {ϖ} := by rw [← hϖ]; exact mem_spanIn_of_mem (hSf.mem_toFinset.1 hs)
    obtain ⟨h, hh, hhom, hu, hm⟩ := L.grad.denom hA₀i hR₀A₀
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hShom ϖ hϖS) (hShom s (hSf.mem_toFinset.1 hs)) hs'
    exact ⟨h, hh, hhom, hu, hm⟩
  choose! b hb using hden
  have hfA₀ : (∏ s ∈ hSf.toFinset, b s) ∈ A₀ := A₀.prod_mem fun s hs => (hb s hs).1
  have hfu : IsUnitIn R₀ (∏ s ∈ hSf.toFinset, b s) := isUnitIn_prod _ _ fun s hs => (hb s hs).2.2.1
  have hfhom := isHomogeneous_prod B.F.G _ _ fun s hs => (hb s hs).2.1
  obtain ⟨hAc, hAspec⟩ := L.base.away_chart hA₀c hfA₀ hfu.2.1
  have hAi := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.isHomogeneousSubalgebra_localizationAway L.grad hA₀i hfhom
  have hR₀A : R₀ ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway A₀ (∏ s ∈ hSf.toFinset, b s)) := by rw [hAspec]; exact ⟨hR₀A₀, hfu⟩
  have hAX : spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway A₀ (∏ s ∈ hSf.toFinset, b s)) ⊆ B.space := by
    rw [hAspec]; exact fun R hR => hA₀X hR.1
  have hϖA : ϖ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway A₀ (∏ s ∈ hSf.toFinset, b s) := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ChartGradings.le_localizationAway A₀ _ (hgen.1 hϖS)
  have hπ : ∀ R ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway A₀ (∏ s ∈ hSf.toFinset, b s)), B.F.π R = spanIn R {ϖ} := by
    intro R hR
    rw [hAspec] at hR
    obtain ⟨hRA₀, hRf⟩ := hR
    rw [hgen.2 R hRA₀]
    have hA₀R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_of_mem_spec hRA₀
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset (S := Submodule.span R {ϖ})
      intro s hs
      have hsT : s ∈ hSf.toFinset := hSf.mem_toFinset.2 hs
      obtain ⟨-, -, -, hm⟩ := hb s hsT
      have hbu : IsUnitIn R (b s) := isUnitIn_of_isUnitIn_prod _ _ (fun t ht => hA₀R (hb t ht).1) hRf hsT
      obtain ⟨r, hr, hre⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 hm
      have hbs0 := hbu.2.1
      have : s = (r * (b s)⁻¹) * ϖ := by
        rw [mul_right_comm, ← hre]; field_simp
      rw [this]; exact mul_mem_spanIn (R.mul_mem (hA₀R hr) hbu.2.2) rfl
    · exact spanIn_subset_of_subset (S := Submodule.span R S) (Set.singleton_subset_iff.2 (Submodule.subset_span hϖS))
  obtain ⟨T, hTf, hThom, hTA⟩ := L.grad.gens hAi hAc.1
  let θ : Fin (hTf.toFinset.card + D) → B.K :=
    Fin.append (fun a : Fin hTf.toFinset.card => ((hTf.toFinset.equivFin.symm a : B.K))) (fun _ : Fin D => (0 : B.K))
  have hθ : Algebra.adjoin k (Set.range θ) = Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.localizationAway A₀ (∏ s ∈ hSf.toFinset, b s) := by
    rw [hTA]; apply le_antisymm
    · rw [Algebra.adjoin_le_iff]; rintro _ ⟨a, rfl⟩
      induction a using Fin.addCases with
      | left a =>
        simp only [θ, Fin.append_left]
        exact Algebra.subset_adjoin (hTf.mem_toFinset.1 (hTf.toFinset.equivFin.symm a).2)
      | right a => simp only [θ, Fin.append_right]; exact zero_mem _
    · apply Algebra.adjoin_mono; intro t ht
      refine ⟨Fin.castAdd D (hTf.toFinset.equivFin ⟨t, hTf.mem_toFinset.2 ht⟩), ?_⟩
      simp [θ, Fin.append_left]
  have homθ : ∀ a, ∃ w, θ a ∈ B.F.G.pc w := by
    intro a
    induction a using Fin.addCases with
    | left a => simp only [θ, Fin.append_left]; exact hThom _ (hTf.mem_toFinset.1 (hTf.toFinset.equivFin.symm a).2)
    | right a => simp only [θ, Fin.append_right]; exact ⟨0, zero_mem _⟩
  refine ⟨_, θ, ϖ, by omega, ?_⟩
  rw [hθ]
  exact ⟨hAc, hAX, homθ, hShom ϖ hϖS, hϖA, hϖ0, hπ, hR₀A⟩

end

theorem jacobianIdeal_subset_spanIn_jacobianMinors (hJJloc : FittingIdealIndependentOfPresentation k) {K : Type u} [Field K] [Algebra k K] {e : ℕ} {s : Fin e → k}
    {δ : Fin e → Derivation ℤ k k} {D : ℕ} (hG : IsPBasisWithDualDerivations K s δ D) {q : ℕ} {θ : Fin q → K}
    (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ))) {R : Subalgebra k K}
    (hR : R ∈ spec (Algebra.adjoin k (Set.range θ))) : jacobianIdeal δ D R ⊆ spanIn R (jacobianMinors δ θ D) := by
  apply spanIn_subset_of_subset (S := Submodule.span R _)
  rintro x ⟨q', θ', hc', hR', hx⟩
  exact hJJloc K e s δ D hG q q' θ θ' hA hc' R hR hR' hx

theorem mem_normalizedBlowup_of_mem_spec_normalization (L : CommutativeAlgebraHypotheses k) (hJJloc : FittingIdealIndependentOfPresentation k) {e : ℕ} {s : Fin e → k} {δ : Fin e → Derivation ℤ k k}
    {B C : LocalizedFrame k} {D M N₁ : ℕ} (hG : IsPBasisWithDualDerivations B.K s δ D) {i : B.K →ₐ[k] C.K} {lam : C.K}
    (hcube : IsCubeOneVariable B C i lam N₁) {q : ℕ} {θ : Fin q → B.K}
    (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ))) (hAX : spec (Algebra.adjoin k (Set.range θ)) ⊆ B.space)
    {ϖ : B.K} (hϖ0 : ϖ ≠ 0) (hπ : ∀ R' ∈ spec (Algebra.adjoin k (Set.range θ)), B.F.π R' = spanIn R' {ϖ})
    {j : B.K} (hj : j ∈ jacobianMinors δ θ D) (hj0 : j ≠ 0) {P : Subalgebra k C.K}
    (hP : P ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam))) :
    P ∈ normalizedBlowup C.space (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))) ∧
      lam ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) P ∧
      pullback C.space (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D)) P = spanIn P {i j} := by
  classical
  have hOP := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_of_mem_spec hP
  have hO3P : nullChartSubalgebra k δ D M N₁ i θ j ϖ lam ≤ P := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_normalization _).trans hOP
  have hPl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra P := (L.base.spec_iff.1 hP).1
  have hPn : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsNormal P :=
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.isNormal_of_mem_spec (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.isNormal_normalization L.base _) hP
  have hiA : ∀ a ∈ Algebra.adjoin k (Set.range θ), i a ∈ nullChartSubalgebra k δ D M N₁ i θ j ϖ lam :=
    fun a ha => Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
  have hq : ∀ x ∈ jacobianMinors δ θ D, i x / i j ∈ nullChartSubalgebra k δ D M N₁ i θ j ϖ lam :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  have hl : lam ∈ nullChartSubalgebra k δ D M N₁ i θ j ϖ lam := Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
  have hlq : lam / (i j ^ 2 * i ϖ ^ M) ∈ nullChartSubalgebra k δ D M N₁ i θ j ϖ lam :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hϖq : i ϖ ^ N₁ / lam ∈ nullChartSubalgebra k δ D M N₁ i θ j ϖ lam :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨R₀, ⟨hR₀A, hd₀⟩, -⟩ := L.base.centre (CubeCancellation.isLocalSubalgebra_comap i hPl)
    (show Algebra.adjoin k (Set.range θ) ≤ P.comap i from fun a ha => hO3P (hiA a ha))
  have hR₀X := hAX hR₀A
  have hdP : Dominates P (R₀.map i) := CubeCancellation.dominates_map_of_dominates_comap i hd₀
  have hiR : ∀ r ∈ R₀, i r ∈ P := CubeCancellation.map_mem_of_dominates hdP
  have hAR₀ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_of_mem_spec hR₀A
  have hπR₀ := hπ R₀ hR₀A
  have hJq : ∀ x ∈ jacobianIdeal (K := B.K) δ D R₀, i x / i j ∈ P := fun x hx =>
    map_div_mem_of_mem_spanIn i hiR (fun y hy => hO3P (hq y hy)) x (jacobianIdeal_subset_spanIn_jacobianMinors hJJloc hG hA hR₀A hx)
  have hπq : ∀ z ∈ B.F.π R₀, i z / i ϖ ∈ P := by
    intro z hz; rw [hπR₀] at hz
    exact map_div_mem_of_mem_spanIn i hiR (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact div_self_mem P _) z hz
  have hqcP : CubeCancellation.cubeChart i R₀ B.F.π (fun _ : Unit => lam) (fun _ => N₁) ≤ P := by
    apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_le L.base _ hPn
    apply CubeCancellation.adjoin_chartGenerators_le (fun x hx => hiR x hx) (fun _ => hO3P hl)
    intro _ f hf
    rw [CubeCancellation.powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hπR₀] at hf
    obtain ⟨r, hr, rfl⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 hf
    rw [map_mul, map_pow, mul_div_assoc]; exact P.mul_mem (hiR r hr) (hO3P hϖq)
  obtain ⟨R'', ⟨hR''qc, hdR''⟩, -⟩ := L.base.centre hPl hqcP
  have hqcR'' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_of_mem_spec hR''qc
  have hR''l : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R'' := (L.base.spec_iff.1 hR''qc).1
  have hmapqc : R₀.map i ≤ CubeCancellation.cubeChart i R₀ B.F.π (fun _ : Unit => lam) (fun _ => N₁) := by
    rintro _ ⟨x, hx, rfl⟩; exact CubeCancellation.adjoin_chartGenerators_le_cubeChart (CubeCancellation.map_mem_adjoin_chartGenerators hx)
  have hd'' : Dominates R'' (R₀.map i) := by
    refine ⟨hmapqc.trans hqcR'', fun y hy => ⟨hmapqc.trans hqcR'' hy.1, fun hu => ?_⟩⟩
    exact (hdP.2 hy).2 ⟨hdR''.1 hu.1, hu.2.1, hdR''.1 hu.2.2⟩
  have hR''X : R'' ∈ C.space := by
    change R'' ∈ C.F.X; rw [hcube.X_eq]; exact CubeCancellation.mem_monomialCube.2 ⟨R₀, hR₀X, hd'', hR''qc⟩
  have hpF : ∀ X : IdealSheaf k B.K, pullbackIdeal i B.space X R'' = spanIn R'' (i '' X R₀) := fun X =>
    ExistsRoundCodimDrop.pullbackIdeal_apply_eq_spanIn_image L.var B.F.var hR₀X hR''l hd'' X
  have hjJ : j ∈ jacobianIdeal (K := B.K) δ D R₀ := mem_spanIn_of_mem ⟨q, θ, hA, hR₀A, hj⟩
  have hϖπ : ϖ ∈ B.F.π R₀ := by rw [hπR₀]; exact mem_spanIn_of_mem rfl
  have hdh : i j * i ϖ ∈ pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π) R'' := by
    rw [hpF]; exact mem_spanIn_of_mem ⟨j * ϖ, mem_spanIn_of_mem ⟨j, hjJ, ϖ, hϖπ, rfl⟩, map_mul i j ϖ⟩
  have hdg : i j ^ 2 * i ϖ ^ M ∈ pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)) R'' := by
    rw [hpF]
    refine mem_spanIn_of_mem ⟨j ^ 2 * ϖ ^ M, mem_spanIn_of_mem ⟨j ^ 2, ?_, ϖ ^ M, ?_, rfl⟩, by rw [map_mul, map_pow, map_pow]⟩
    · exact Submodule.pow_mem_pow _ (Submodule.subset_span hjJ) 2
    · exact Submodule.pow_mem_pow _ (Submodule.subset_span hϖπ) M
  have hij0 : i j ≠ 0 := (map_ne_zero i).2 hj0
  have hiϖ0 : i ϖ ≠ 0 := (map_ne_zero i).2 hϖ0
  have hdg0 : i j ^ 2 * i ϖ ^ M ≠ 0 := mul_ne_zero (pow_ne_zero _ hij0) (pow_ne_zero _ hiϖ0)
  have hj₀0 : (i j * i ϖ) * (i j ^ 2 * i ϖ ^ M) ≠ 0 := mul_ne_zero (mul_ne_zero hij0 hiϖ0) hdg0
  have hslmem : ∀ a ∈ pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π) R'',
      ∀ b ∈ addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R'',
      a * b ∈ mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))) R'' :=
    fun a ha b hb => mem_spanIn_of_mem ⟨a, ha, b, hb, rfl⟩
  have hj₀ := hslmem _ hdh _ (mem_spanIn_of_mem (Or.inr hdg))
  have hlR'' : lam ∈ R'' := hqcR'' (CubeCancellation.adjoin_chartGenerators_le_cubeChart (CubeCancellation.v_mem_adjoin_chartGenerators (i := i) (R := R₀) (π := B.F.π)
    (v := fun _ : Unit => lam) (N := fun _ => N₁) ()))
  have ha_q : ∀ a ∈ pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π) R'', a / (i j * i ϖ) ∈ P := by
    intro a ha; rw [hpF] at ha
    exact div_mem_of_mem_spanIn hdR''.1 (by rintro _ ⟨y, hy, rfl⟩; exact map_div_mul_mem_of_mem_mulIdeal i hiR hJq hπq y hy) a ha
  have hb_q : ∀ b ∈ addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R'',
      b / (i j ^ 2 * i ϖ ^ M) ∈ P := by
    intro b hb
    refine div_mem_of_mem_spanIn hdR''.1 ?_ b hb
    rintro y (hy | hy)
    · exact div_mem_of_mem_spanIn hdR''.1 (fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hO3P hlq) y hy
    · rw [hpF] at hy
      exact div_mem_of_mem_spanIn hdR''.1 (by
        rintro _ ⟨x, hx, rfl⟩
        exact map_div_mul_mem_of_mem_mulIdeal i hiR (map_div_pow_mem_of_mem_powIdeal i hiR hJq 2) (map_div_pow_mem_of_mem_powIdeal i hiR hπq M) x hx) y hy
  have hsl_q : ∀ f ∈ mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
      (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))) R'',
      f / ((i j * i ϖ) * (i j ^ 2 * i ϖ ^ M)) ∈ P := by
    intro f hf
    refine div_mem_of_mem_spanIn hdR''.1 ?_ f hf
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [← div_mul_div_comm]; exact P.mul_mem (ha_q a ha) (hb_q b hb)
  have hO3le : nullChartSubalgebra k δ D M N₁ i θ j ϖ lam ≤ Algebra.adjoin k ((R'' : Set C.K) ∪
      (fun f => f / ((i j * i ϖ) * (i j ^ 2 * i ϖ ^ M))) ''
        mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
          (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))) R'') := by
    unfold nullChartSubalgebra
    rw [Algebra.adjoin_le_iff]
    rintro y ((⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩) | hy)
    · exact Algebra.subset_adjoin (Or.inl (hd''.1 ⟨a, hAR₀ ha, rfl⟩))
    · have hxJ : x ∈ jacobianIdeal (K := B.K) δ D R₀ := mem_spanIn_of_mem ⟨q, θ, hA, hR₀A, hx⟩
      have hmem := hslmem (i x * i ϖ) (by
        rw [hpF]; exact mem_spanIn_of_mem ⟨x * ϖ, mem_spanIn_of_mem ⟨x, hxJ, ϖ, hϖπ, rfl⟩, map_mul i x ϖ⟩) _
        (mem_spanIn_of_mem (Or.inr hdg))
      refine Algebra.subset_adjoin (Or.inr ⟨_, hmem, ?_⟩)
      rw [div_eq_div_iff hj₀0 hij0]; ring
    · rcases hy with rfl | rfl | rfl
      · exact Algebra.subset_adjoin (Or.inl hlR'')
      · have hmem := hslmem _ hdh _ (mem_spanIn_of_mem (Or.inl (mem_spanIn_of_mem rfl)))
        refine Algebra.subset_adjoin (Or.inr ⟨_, hmem, ?_⟩)
        rw [div_eq_div_iff hj₀0 hdg0]; ring
      · refine Algebra.subset_adjoin (Or.inl ?_)
        have h3 := CubeCancellation.div_mem_adjoin_chartGenerators (i := i) (R := R₀) (π := B.F.π) (v := fun _ : Unit => lam)
          (N := fun _ => N₁) () (f := ϖ ^ N₁) (by rw [CubeCancellation.powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hπR₀]; exact mem_spanIn_of_mem rfl)
        rw [map_pow] at h3
        exact hqcR'' (CubeCancellation.adjoin_chartGenerators_le_cubeChart h3)
  have hÂP : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (Algebra.adjoin k ((R'' : Set C.K) ∪
      (fun f => f / ((i j * i ϖ) * (i j ^ 2 * i ϖ ^ M))) ''
        mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
          (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))) R'')) ≤ P := by
    apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_le L.base _ hPn
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact hdR''.1 hy
    · exact hsl_q f hf
  have hPÂ := L.base.mid hP (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_mono L.base hO3le) hÂP
  refine ⟨⟨R'', hR''X, _, hj₀, hj₀0, _, rfl, hPÂ, hdR''⟩, ?_, ?_⟩
  · rw [← div_mul_cancel₀ lam hdg0]; exact mul_mem_spanIn (hO3P hlq) ⟨R'', hR''X, hdR'', hdg⟩
  · rw [ExistsRoundCodimDrop.pullback_eq_of_isDeterminedNear L.idls C.F.var hR''X hPl hdR'' (ExistsRoundCodimDrop.isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hPl _),
      ExistsRoundCodimDrop.pullbackIdeal_apply_eq_spanIn_image L.var B.F.var hR₀X hPl hdP]
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset (S := Submodule.span P {i j})
      rintro _ ⟨x, hx, rfl⟩
      rw [← div_mul_cancel₀ (i x) hij0]; exact mul_mem_spanIn (hJq x hx) rfl
    · exact spanIn_subset_of_subset (S := Submodule.span P _) (Set.singleton_subset_iff.2 (Submodule.subset_span ⟨j, hjJ, rfl⟩))

theorem det_mem {K : Type u} [Field K] [Algebra k K] {n : Type} [Fintype n] [DecidableEq n] (S : Subalgebra k K)
    (Mx : Matrix n n K) (h : ∀ a b, Mx a b ∈ S) : Mx.det ∈ S := by
  rw [Matrix.det_apply]
  refine S.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (S.prod_mem fun a _ => h _ _) _

theorem jacobianMinors_subset_adjoin {K : Type u} [Field K] [Algebra k K] {e q : ℕ} (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K)
    (D : ℕ) : jacobianMinors δ θ D ⊆ Algebra.adjoin k (Set.range θ) := by
  rintro x ⟨g, C', -, -, rfl⟩
  refine det_mem _ _ fun a b => ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  simp only [Matrix.submatrix_apply, id]
  rcases C' b with c | c
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem nullChartSubalgebra_fg (L : CommutativeAlgebraHypotheses k) {e q : ℕ} {δ : Fin e → Derivation ℤ k k} {D M N₁ : ℕ} {K K' : Type u} [Field K]
    [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {θ : Fin q → K}
    (hA : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ))) (j ϖ : K) (lam : K') :
    (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam).FG := by
  classical
  have := (L.base.chart hA).1
  obtain ⟨T, hTs, hTf, hTspan⟩ := L.base.fin_span (A := Algebra.adjoin k (Set.range θ)) inferInstance
    (jacobianMinors_subset_adjoin δ θ D)
  let G : Set K' := i '' Set.range θ ∪ (fun x => i x / i j) '' T ∪ {lam, lam / (i j ^ 2 * i ϖ ^ M), i ϖ ^ N₁ / lam}
  have hGf : G.Finite := ((Set.finite_range θ).image _ |>.union (hTf.image _)).union (by simp)
  have hA' : ∀ a ∈ Algebra.adjoin k (Set.range θ), i a ∈ Algebra.adjoin k G := by
    intro a ha
    have : i a ∈ (Algebra.adjoin k (Set.range θ)).map i := Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at this
    exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) this
  have heq : nullChartSubalgebra k δ D M N₁ i θ j ϖ lam = Algebra.adjoin k G := by
    apply le_antisymm
    · unfold nullChartSubalgebra
      rw [Algebra.adjoin_le_iff]
      rintro y ((⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩) | hy)
      · exact hA' a ha
      · have hx' : x ∈ spanIn (Algebra.adjoin k (Set.range θ)) T := by rw [hTspan]; exact mem_spanIn_of_mem hx
        exact map_div_mem_of_mem_spanIn i hA' (fun t ht => Algebra.subset_adjoin (Or.inl (Or.inr ⟨t, ht, rfl⟩))) x hx'
      · exact Algebra.subset_adjoin (Or.inr hy)
    · rw [Algebra.adjoin_le_iff]
      rintro y ((⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨x, hx, rfl⟩) | hy)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨θ a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨x, hTs hx, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr hy)
  rw [heq]
  exact Subalgebra.fg_def.2 ⟨G, hGf, rfl⟩

theorem mem_spec_of_le (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {O : Subalgebra k K} (hsub : spec O ⊆ W) {R : Subalgebra k K} (hR : R ∈ W) (hRl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R)
    (hOR : O ≤ R) : R ∈ spec O := by
  obtain ⟨R', ⟨hR', hd⟩, -⟩ := L.base.centre hRl hOR
  have e := L.var.dom_eq hW hR (hsub hR') hRl ⟨le_rfl, subset_rfl⟩ hd
  rw [e]; exact hR'

theorem exists_chart_nullChartSubalgebra_le (L : CommutativeAlgebraHypotheses k) (hJJloc : FittingIdealIndependentOfPresentation k) {e : ℕ} {s : Fin e → k} {δ : Fin e → Derivation ℤ k k}
    {B C : LocalizedFrame k} {D M N₁ : ℕ} (hG : IsPBasisWithDualDerivations B.K s δ D) {i : B.K →ₐ[k] C.K} {lam : C.K}
    (hcube : IsCubeOneVariable B C i lam N₁) (hJI : IsCoherentIdeal B.space (jacobianIdeal (K := B.K) δ D)) {F' : TorusVarietyWithBoundary k C.K C.j}
    (hX' : F'.X = {R ∈ normalizedBlowup C.space (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))) |
        lam ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R})
    {R : Subalgebra k C.K} (hRF : R ∈ F'.X) (hpr : IsPrincipalAt (pullback C.space (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D))) R) :
    ∃ (q l : ℕ) (θ : Fin q → B.K) (g : Fin l → MvPolynomial (Fin q) k) (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (ϖ : B.K),
      (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) ∧ spec (Algebra.adjoin k (Set.range θ)) ⊆ B.space ∧
        (∀ a, ∃ w, θ a ∈ B.F.G.pc w) ∧ (∃ w, ϖ ∈ B.F.G.pc w) ∧ ϖ ∈ Algebra.adjoin k (Set.range θ) ∧
        (∀ R' ∈ spec (Algebra.adjoin k (Set.range θ)), B.F.π R' = spanIn R' {ϖ}) ∧
        (∀ a, MvPolynomial.aeval θ (g a) = 0) ∧ l + D = q + e ∧
        ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det ≠ 0 ∧
        (∀ R₁ ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
            (((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det) ϖ lam)),
          pullback C.space (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D)) R₁ =
            spanIn R₁ {i (((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det)}) ∧
        spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ
            (((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det) ϖ lam)) ⊆ F'.X) ∧
      nullChartSubalgebra k δ D M N₁ i θ (((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det) ϖ lam ≤ R := by
  classical
  have hRF' := hRF
  rw [hX'] at hRF'
  obtain ⟨hz, hlamR⟩ := hRF'
  have hz' := hz
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
  have hzl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
  have hR'm : R' ∈ monomialCube i B.F.X B.F.π (fun _ : Unit => lam) (fun _ => N₁) := by
    have h := hcube.X_eq; change R' ∈ C.F.X at hR'; rw [h] at hR'; exact hR'
  obtain ⟨R₀, hR₀, h₀, hR'qc⟩ := CubeCancellation.mem_monomialCube.1 hR'm
  have h₀' := dominates_trans hd h₀
  have hqcR : CubeCancellation.cubeChart i R₀ B.F.π (fun _ : Unit => lam) (fun _ => N₁) ≤ R :=
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_of_mem_spec hR'qc).trans hd.1
  obtain ⟨q, θ, ϖ, hqD, hA, hAX, hθh, hϖh, hϖA, hϖ0, hπ, hR₀A⟩ := exists_isAffineChart_mem_spec L B D hR₀
  have hAR₀ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_of_mem_spec hR₀A
  have hiR : ∀ r ∈ R₀, i r ∈ R := CubeCancellation.map_mem_of_dominates h₀'
  have hpJ : pullback C.space (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D)) R = spanIn R (i '' jacobianIdeal (K := B.K) δ D R₀) := by
    rw [ExistsRoundCodimDrop.pullback_eq_of_isDeterminedNear L.idls C.F.var hR' hzl hd (ExistsRoundCodimDrop.isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl _),
      ExistsRoundCodimDrop.pullbackIdeal_apply_eq_spanIn_image L.var B.F.var hR₀ hzl h₀']
  have hspan : spanIn R (i '' jacobianIdeal (K := B.K) δ D R₀) = spanIn R (i '' jacobianMinors δ θ D) := by
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset (S := Submodule.span R (i '' jacobianMinors δ θ D))
      rintro _ ⟨x, hx, rfl⟩
      exact map_mem_spanIn_image i hiR x (jacobianIdeal_subset_spanIn_jacobianMinors hJJloc hG hA hR₀A hx)
    · exact Submodule.span_mono (Set.image_mono fun x hx => mem_spanIn_of_mem ⟨q, θ, hA, hR₀A, hx⟩)
  obtain ⟨g₁, hg₁⟩ := hpr
  obtain ⟨x₀, hx₀, hx₀0⟩ := ExistsRoundCodimDrop.exists_ne_zero_mem_of_isCoherentIdeal L.var L.idls B.F.var hJI hR₀
  have hg₁0 : g₁ ≠ 0 := by
    rintro rfl
    have h1 : i x₀ ∈ spanIn R {(0 : C.K)} := by rw [← hg₁, hpJ]; exact mem_spanIn_of_mem ⟨x₀, hx₀, rfl⟩
    obtain ⟨r, -, hr⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 h1
    exact hx₀0 ((map_eq_zero_iff i i.toRingHom.injective).1 (by rw [hr, mul_zero]))
  obtain ⟨t, ⟨j, hj, rfl⟩, ht0, ht⟩ := L.base.gen_of_princ hzl hg₁0 (hspan.symm.trans (hpJ.symm.trans hg₁))
  have hj0 : j ≠ 0 := fun h => ht0 (by rw [h, map_zero])
  have hJR : spanIn R (i '' jacobianIdeal (K := B.K) δ D R₀) = spanIn R {i j} := hspan.trans ht
  have hJq : ∀ x ∈ jacobianIdeal (K := B.K) δ D R₀, i x / i j ∈ R := by
    intro x hx
    have h1 : i x ∈ spanIn R {i j} := by rw [← hJR]; exact mem_spanIn_of_mem ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hre⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 h1
    rw [hre, mul_div_cancel_right₀ _ ht0]; exact hr
  have hπq : ∀ z ∈ B.F.π R₀, i z / i ϖ ∈ R := by
    intro z hz; rw [hπ R₀ hR₀A] at hz
    exact map_div_mem_of_mem_spanIn i hiR (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact div_self_mem R _) z hz
  have hj' := hj
  obtain ⟨g, C', hg, hC', hjdef⟩ := hj'
  obtain ⟨σv, hσv⟩ := exists_sumEquiv_inl_eq_of_card_eq (α := Fin q ⊕ Fin e) (l := q + e - D) (D := D)
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega) C' hC'
  have hσ : (fun a => σv (Sum.inl a)) = C' := funext hσv
  have hjeq : ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det = j := by rw [hσ, hjdef]
  refine ⟨q, q + e - D, θ, g, σv, ϖ, ?_⟩
  rw [hjeq]
  have hsub : ∀ P ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i θ j ϖ lam)),
      P ∈ F'.X ∧ pullback C.space (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D)) P = spanIn P {i j} := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := mem_normalizedBlowup_of_mem_spec_normalization L hJJloc hG hcube hA hAX hϖ0 hπ hj hj0 hP
    rw [hX']; exact ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨hA, hAX, hθh, hϖh, hϖA, hπ, hg, by omega, hj0, fun P hP => (hsub P hP).2, fun P hP => (hsub P hP).1⟩, ?_⟩
  unfold nullChartSubalgebra
  rw [Algebra.adjoin_le_iff]
  rintro y ((⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩) | hy)
  · exact hiR a (hAR₀ ha)
  · exact hJq x (mem_spanIn_of_mem ⟨q, θ, hA, hR₀A, hx⟩)
  · rcases hy with hy | hy | hy
    · rw [hy]; exact hqcR (CubeCancellation.adjoin_chartGenerators_le_cubeChart (CubeCancellation.v_mem_adjoin_chartGenerators (i := i) (R := R₀) (π := B.F.π)
        (v := fun _ : Unit => lam) (N := fun _ => N₁) ()))
    · have hpg : pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R =
          spanIn R (i '' (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)) R₀) := by
        rw [ExistsRoundCodimDrop.pullback_eq_of_isDeterminedNear L.idls C.F.var hR' hzl hd (ExistsRoundCodimDrop.isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl _),
          ExistsRoundCodimDrop.pullbackIdeal_apply_eq_spanIn_image L.var B.F.var hR₀ hzl h₀']
      rw [hy]; rw [hpg] at hlamR
      exact div_mem_of_mem_spanIn le_rfl (by
        rintro _ ⟨x, hx, rfl⟩
        exact map_div_mul_mem_of_mem_mulIdeal i hiR (map_div_pow_mem_of_mem_powIdeal i hiR hJq 2) (map_div_pow_mem_of_mem_powIdeal i hiR hπq M) x hx) _ hlamR
    · have h3 := CubeCancellation.div_mem_adjoin_chartGenerators (i := i) (R := R₀) (π := B.F.π) (v := fun _ : Unit => lam)
        (N := fun _ => N₁) () (f := ϖ ^ N₁) (by rw [CubeCancellation.powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton (hπ R₀ hR₀A)]; exact mem_spanIn_of_mem rfl)
      rw [map_pow] at h3
      rw [Set.mem_singleton_iff.1 hy]; exact hqcR (CubeCancellation.adjoin_chartGenerators_le_cubeChart h3)

theorem mem_tube_of_lt_idealNorm (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) {e : ℕ} {δ : Fin e → Derivation ℤ k k}
    {B C : LocalizedFrame k} {D M M₀ N₁ : ℕ} {i : B.K →ₐ[k] C.K} {lam : C.K} (hcube : IsCubeOneVariable B C i lam N₁)
    (hpow : ∀ R ∈ B.space, powIdeal B.boundaryIdeal M₀ R ⊆ jacobianIdeal (K := B.K) δ D R)
    (hsl : C.IsStable (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))))
    (hgC : C.IsStable (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))
    (hhC : C.IsStable (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π)))
    (haddC : C.IsStable (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))))
    (hlamC : C.IsStable (principalIdeal lam))
    {F' : TorusVarietyWithBoundary k C.K C.j} {c' : PresentationChain F' F'.X}
    (hloc : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))))
    (hX' : F'.X = {R ∈ normalizedBlowup C.space (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))) |
        lam ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R}) :
    ∀ u ∈ C.F.tube C.space, u.v lam < idealNorm C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) u →
      u ∈ F'.tube F'.X := by
  intro u hu hlt
  have hu' := hu
  obtain ⟨huR, hu1, R₁, hR₁, hc₁⟩ := hu'
  obtain ⟨w, hw, hr, -⟩ := (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.2.1 u hu
  obtain ⟨hwR, hw1, -⟩ := hw
  have hwRe : w.R = u.R.comap i := hr.1
  have hul : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra u.R := isLocalSubalgebra_of_mem_variety L.base L.var C.F.var huR
  have hdw : Dominates u.R (w.R.map i) := by
    rw [hwRe]; exact CubeCancellation.dominates_map_of_dominates_comap i ⟨le_rfl, subset_rfl⟩
  have h1π : (1 : B.K) ∈ B.boundaryIdeal w.R := by
    show (1 : B.K) ∈ pullback B.F.X B.F.π w.R
    rw [L.idls.pull_self B.F.var B.F.idl hwR]; exact hw1
  have h1J : (1 : B.K) ∈ jacobianIdeal (K := B.K) δ D w.R := by
    have := hpow w.R hwR (Submodule.pow_mem_pow _ (Submodule.subset_span h1π) M₀)
    rwa [one_pow] at this
  have hpF : ∀ X : IdealSheaf k B.K, pullbackIdeal i B.space X u.R = spanIn u.R (i '' X w.R) := fun X =>
    ExistsRoundCodimDrop.pullbackIdeal_apply_eq_spanIn_image L.var B.F.var hwR hul hdw X
  have h1h : (1 : C.K) ∈ pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π) u.R := by
    rw [hpF]; exact mem_spanIn_of_mem ⟨1, mem_spanIn_of_mem ⟨1, h1J, 1, hw1, (mul_one 1).symm⟩, map_one i⟩
  have h1g : (1 : C.K) ∈ pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)) u.R := by
    rw [hpF]
    refine mem_spanIn_of_mem ⟨1, mem_spanIn_of_mem ⟨1, ?_, 1, ?_, (mul_one 1).symm⟩, map_one i⟩
    · have := Submodule.pow_mem_pow (Submodule.span w.R (jacobianIdeal (K := B.K) δ D w.R)) (Submodule.subset_span h1J) 2
      rwa [one_pow] at this
    · have := Submodule.pow_mem_pow (Submodule.span w.R (B.F.π w.R)) (Submodule.subset_span hw1) M
      rwa [one_pow] at this
  have h1sl : (1 : C.K) ∈ mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
      (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))) u.R :=
    mem_spanIn_of_mem ⟨1, h1h, 1, mem_spanIn_of_mem (Or.inr h1g), (mul_one 1).symm⟩
  have hnv := L.localResolutionHypotheses.nv C.K C.j C.F C.space _ C.F.var C.F.inv hsl.1.1 hsl.1.2.1
  obtain ⟨R', ⟨hR'n, hcR'⟩, -⟩ := hnv.2.2.2.2 u ⟨R₁, hR₁, hc₁⟩ ⟨u.R, huR, rfl, h1sl⟩
  have hlamR : ∀ R ∈ C.space, lam ∈ R := fun R hR => (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R hR).1
  have huV : u.R ∈ F'.X := by
    rw [hX']
    refine ⟨hnv.2.2.2.1 u.R huR h1sl, ?_⟩
    have : lam * 1 ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) u.R :=
      mul_mem_spanIn (hlamR u.R huR) ⟨u.R, huR, ⟨le_rfl, subset_rfl⟩, h1g⟩
    rwa [mul_one] at this
  have hR'V : R' ∈ F'.X := by
    rw [hX']
    refine ⟨hR'n, ?_⟩
    have hprin := (L.normalizedBlowup.var C.F.var hsl.1.1).2.2.1 R' hR'n
    obtain ⟨-, hpadd⟩ := (Cc.cn.pr_mul hsl.1 hhC.1 haddC.1 hR'n).1 hprin
    have hcomm : addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) =
        addIdeal (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) (principalIdeal lam) := by
      funext R; unfold addIdeal; rw [Set.union_comm]
    rw [hcomm] at hpadd
    have hle : idealNorm C.F.X (principalIdeal lam) u ≤ idealNorm C.F.X (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) u := by
      refine le_trans ?_ hlt.le
      apply Real.sSup_le _ (u.nonneg lam)
      rintro t ⟨R, hR, hcR, f, hf, rfl⟩
      obtain ⟨r, hr, rfl⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 hf
      rw [u.mul r (hcR.1 hr) lam (hcR.1 (hlamR R hR))]
      exact mul_le_of_le_one_left (u.nonneg lam) ((hcR.2 r hr).1)
    have hsub := (Cc.cn.level hsl.1 hgC.1 hlamC.1 hR'n hpadd ⟨huR, hu1, R', rfl, hcR'⟩).2 hle
    obtain ⟨R'', hR'', -, -, -, -, -, -, hd⟩ := hR'n
    apply hsub
    exact mem_spanIn_of_mem ⟨R'', hR'', hd, mem_spanIn_of_mem rfl⟩
  refine ⟨huV, ?_, R', hR'V, hcR'⟩
  rw [hloc.π_eq u.R huV]
  exact mem_spanIn_of_mem ⟨u.R, huR, ⟨le_rfl, subset_rfl⟩, hu1⟩

variable (k) in
def GoodDescendsAlongCube : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ), IsCubeOneVariable A B i μ N →
  ∀ R ∈ B.space, IsLogRegular (pullback B.space B.F.π) R → ∀ R₀ ∈ A.space, Dominates R (R₀.map i) → IsLogRegular (pullback A.space A.F.π) R₀

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mul_mem_spanIn_of_forall_mul_mem {R : Subalgebra k L} {X Y Z : Set L} {a b : L} (ha : a ∈ spanIn R X) (hb : b ∈ spanIn R Y)
    (h : ∀ x ∈ X, ∀ y ∈ Y, x * y ∈ spanIn R Z) : a * b ∈ spanIn R Z := by
  have h1 : a * b ∈ Submodule.span R X * Submodule.span R Y := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h1
  exact (Submodule.span_le.2 (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact h x hx y hy)) h1

theorem mul_mem_monomials {π : IdealSheaf k L} {R : Subalgebra k L} {m m' : L} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  refine ⟨hfR, a + b, ?_⟩
  obtain ⟨r, hr, hre⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 ha
  obtain ⟨r', hr', hre'⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 hb
  rw [pow_add, hre, hre']
  have : r * m * (r' * m') = (r * r') * (m * m') := by ring
  rw [this]; exact mul_mem_spanIn (R.mul_mem hr hr') rfl

theorem one_mem_monomials {π : IdealSheaf k L} {R : Subalgebra k L} (hπ : π R ⊆ R) : (1 : L) ∈ monomials π R := by
  refine ⟨one_mem R, one_ne_zero, fun f hf => ⟨hπ hf, 1, ?_⟩⟩
  rw [pow_one, ← mul_one f]; exact mul_mem_spanIn (hπ hf) rfl

theorem pow_mem_monomials {π : IdealSheaf k L} {R : Subalgebra k L} (hπ : π R ⊆ R) {m : L} (hm : m ∈ monomials π R) :
    ∀ n : ℕ, m ^ n ∈ monomials π R
  | 0 => by rw [pow_zero]; exact one_mem_monomials hπ
  | n + 1 => by rw [pow_succ]; exact mul_mem_monomials (pow_mem_monomials hπ hm n) hm

end

theorem mem_of_mem_normalizedBlowup_one (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W (fun R => (R : Set K))) : R ∈ W := by
  obtain ⟨R', hR', j, hj, hj0, A, rfl, hRA, hd⟩ := hR
  have hR'n : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsNormal R' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties.normal_of_mem L.base L.var hW hR'
  have hAR := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_of_mem_spec hRA
  have hjinv : j⁻¹ ∈ R := by
    have : (1 : K) / j ∈ Algebra.adjoin k ((R' : Set K) ∪ (fun f => f / j) '' (R' : Set K)) :=
      Algebra.subset_adjoin (Or.inr ⟨1, one_mem R', rfl⟩)
    rw [one_div] at this
    exact hAR (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.le_normalization _ this)
  have hjU : IsUnitIn R' j := by
    by_contra hn
    have := hd.2 ⟨hj, hn⟩
    exact this.2 ⟨hd.1 hj, hj0, hjinv⟩
  have hle : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (Algebra.adjoin k ((R' : Set K) ∪ (fun f => f / j) '' (R' : Set K))) ≤ R' := by
    apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_le L.base _ hR'n
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact hy
    · show f / j ∈ R'
      rw [div_eq_mul_inv]; exact R'.mul_mem hf hjU.2.2
  have hspec := L.base.mid hRA hle hd.1
  exact ((L.var.gen hW hR').1 hspec).1

theorem isLogRefinement_oneIdeal_of_isStable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hGD : GoodDescendsAlongCube k) (hJm : JacobianIdealMonomialAtGood k) {e : ℕ}
    {s : Fin e → k} {δ : Fin e → Derivation ℤ k k} {B C : LocalizedFrame k} {D M N₁ : ℕ} (hG : IsPBasisWithDualDerivations B.K s δ D)
    {i : B.K →ₐ[k] C.K} {lam : C.K} (hcube : IsCubeOneVariable B C i lam N₁)
    (hsl : C.IsStable (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))))) :
    IsLogRefinement C.F (LocalizedFrame.oneIdeal C) (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))) := by
  classical
  intro w hw R S hR hS
  have hone : C.IsStable (LocalizedFrame.oneIdeal C) := (Cc.see.st C).1
  have hdom : Dominates S R := by
    refine (Cc.cn.dom hone.1 hsl.1 hw hR hS).2 ?_
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd₂⟩ := hS.1
    refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
    · apply spanIn_subset_of_subset (S := Submodule.span S {(1 : C.K)})
      rintro f ⟨R₃, hR₃, hd₃, hf⟩
      have hf' : f ∈ R₃ := hf
      rw [← mul_one f]; exact mul_mem_spanIn (hd₃.1 hf') rfl
    · apply spanIn_subset_of_subset (S := Submodule.span S _)
      rintro _ rfl
      exact Submodule.subset_span ⟨R₂, hR₂, hd₂, one_mem R₂⟩
  refine ⟨hdom, fun hgood => ?_⟩
  have hRX : R ∈ C.space := mem_of_mem_normalizedBlowup_one L C.F.var hR.1
  have hRm : R ∈ monomialCube i B.F.X B.F.π (fun _ : Unit => lam) (fun _ => N₁) := by
    have h := hcube.X_eq; have h2 : R ∈ C.F.X := hRX; rw [h] at h2; exact h2
  obtain ⟨R₀, hR₀, h₀, -⟩ := CubeCancellation.mem_monomialCube.1 hRm
  have hRl := isLocalSubalgebra_of_mem_variety L.base L.var C.F.var hRX
  have hgB : IsLogRegular B.F.π R₀ := by
    have := hGD B C i lam N₁ hcube R hRX hgood R₀ hR₀ h₀
    unfold IsLogRegular at this ⊢
    rwa [L.idls.pull_self B.F.var B.F.idl hR₀] at this
  have hJspan : jacobianIdeal (K := B.K) δ D R₀ = spanIn R₀ (jacobianIdeal (K := B.K) δ D R₀ ∩ monomials B.F.π R₀) :=
    hJm B.K e s δ D hG B.F R₀ hR₀ hgB
  obtain ⟨g₀, hg₀⟩ := B.pp R₀ hR₀
  have hπR₀ : B.F.π R₀ ⊆ R₀ := (L.idls.at_pt (isOpenIn_self L.var B.F.var) B.F.idl hR₀).1
  have hg₀π : g₀ ∈ B.F.π R₀ := by rw [hg₀]; exact mem_spanIn_of_mem rfl
  have hg₀0 : g₀ ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := ExistsRoundCodimDrop.exists_ne_zero_mem_of_isCoherentIdeal L.var L.idls B.F.var B.F.idl hR₀
    rintro rfl; rw [hg₀] at hx; obtain ⟨r, -, hr⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 hx
    exact hx0 (by rw [hr, mul_zero])
  have hg₀m : g₀ ∈ monomials B.F.π R₀ := ⟨hπR₀ hg₀π, hg₀0, by
    rw [hg₀]; exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.spanIn_subset_radicalIn
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.subset_radicalIn (Set.singleton_subset_iff.2 (hπR₀ hg₀π)))⟩
  set Jm := jacobianIdeal (K := B.K) δ D R₀ ∩ monomials B.F.π R₀ with hJm_def
  have hh : mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π R₀ ⊆ spanIn R₀ (Jm * ({g₀} : Set B.K)) := by
    apply spanIn_subset_of_subset (S := Submodule.span R₀ _)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hJspan] at ha; rw [hg₀] at hb
    exact mul_mem_spanIn_of_forall_mul_mem ha hb (fun x hx y hy => mem_spanIn_of_mem ⟨x, hx, y, hy, rfl⟩)
  have hg : mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M) R₀ ⊆ spanIn R₀ (Jm * Jm * ({g₀ ^ M} : Set B.K)) := by
    apply spanIn_subset_of_subset (S := Submodule.span R₀ _)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ spanIn R₀ (Jm * Jm) := by
      change a ∈ ((Submodule.span R₀ (jacobianIdeal (K := B.K) δ D R₀)) ^ 2 : Submodule R₀ B.K) at ha
      rw [hJspan, spanIn, Submodule.span_eq, pow_two, Submodule.span_mul_span] at ha
      exact ha
    have hb' : b ∈ spanIn R₀ {g₀ ^ M} := by rw [CubeCancellation.powIdeal_eq_spanIn_pow_of_eq_spanIn_singleton hg₀] at hb; exact hb
    exact mul_mem_spanIn_of_forall_mul_mem ha' hb' (fun x hx y hy => mem_spanIn_of_mem ⟨x, hx, y, hy, rfl⟩)
  have hiR : ∀ r ∈ R₀, i r ∈ R := CubeCancellation.map_mem_of_dominates h₀
  have hpF : ∀ X : IdealSheaf k B.K, pullbackIdeal i B.space X R = spanIn R (i '' X R₀) := fun X =>
    ExistsRoundCodimDrop.pullbackIdeal_apply_eq_spanIn_image L.var B.F.var hR₀ hRl h₀ X
  have hhR : pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π) R ⊆ spanIn R (i '' (Jm * ({g₀} : Set B.K))) := by
    rw [hpF]; apply spanIn_subset_of_subset (S := Submodule.span R _); rintro _ ⟨y, hy, rfl⟩; exact map_mem_spanIn_image i hiR y (hh hy)
  have hgR : pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)) R ⊆
      spanIn R (i '' (Jm * Jm * ({g₀ ^ M} : Set B.K))) := by
    rw [hpF]; apply spanIn_subset_of_subset (S := Submodule.span R _); rintro _ ⟨y, hy, rfl⟩; exact map_mem_spanIn_image i hiR y (hg hy)
  have haddR : addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R ⊆
      spanIn R ({lam} ∪ i '' (Jm * Jm * ({g₀ ^ M} : Set B.K))) := by
    apply spanIn_subset_of_subset (S := Submodule.span R _)
    rintro y (hy | hy)
    · exact Submodule.span_mono Set.subset_union_left hy
    · exact Submodule.span_mono Set.subset_union_right (hgR hy)
  have hslR : mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
      (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)))) R =
      spanIn R (i '' (Jm * ({g₀} : Set B.K)) * ({lam} ∪ i '' (Jm * Jm * ({g₀ ^ M} : Set B.K)))) := by
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset (S := Submodule.span R _)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact mul_mem_spanIn_of_forall_mul_mem (hhR ha) (haddR hb) (fun x hx y hy => mem_spanIn_of_mem ⟨x, hx, y, hy, rfl⟩)
    · apply spanIn_subset_of_subset (S := Submodule.span R _)
      rintro _ ⟨_, ⟨x', ⟨a, ha, g', hg', rfl⟩, rfl⟩, y, hy, rfl⟩
      refine mem_spanIn_of_mem ⟨i (a * g'), ?_, y, ?_, rfl⟩
      · rw [hpF]
        exact mem_spanIn_of_mem ⟨a * g', mem_spanIn_of_mem ⟨a, ha.1, g', (Set.mem_singleton_iff.1 hg') ▸ hg₀π, rfl⟩, rfl⟩
      · rcases hy with hy | ⟨_, ⟨_, ⟨a1, ha1, b1, hb1, rfl⟩, gm, hgm, rfl⟩, rfl⟩
        · rw [Set.mem_singleton_iff.1 hy]; exact mem_spanIn_of_mem (Or.inl (mem_spanIn_of_mem rfl))
        · refine mem_spanIn_of_mem (Or.inr ?_)
          rw [hpF]
          refine mem_spanIn_of_mem ⟨a1 * b1 * gm, mem_spanIn_of_mem ⟨a1 * b1, ?_, gm, ?_, rfl⟩, rfl⟩
          · show a1 * b1 ∈ ((Submodule.span R₀ (jacobianIdeal (K := B.K) δ D R₀)) ^ 2 : Submodule R₀ B.K)
            rw [pow_two]
            exact Submodule.mul_mem_mul (Submodule.subset_span ha1.1) (Submodule.subset_span hb1.1)
          · rw [Set.mem_singleton_iff.1 hgm]
            exact Submodule.pow_mem_pow _ (Submodule.subset_span hg₀π) M
  have hπC : pullback C.space C.F.π R = spanIn R (i '' B.F.π R₀) := by
    rw [L.idls.pull_self C.F.var C.F.idl hRX, hcube.π_eq R hRX, hpF]
  have hmap : ∀ m ∈ monomials B.F.π R₀, i m ∈ monomials (pullback C.space C.F.π) R := by
    intro m hm
    refine ⟨hiR m hm.1, (map_ne_zero i).2 hm.2.1, ?_⟩
    rw [hπC]
    apply Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents.spanIn_subset_radicalIn
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨hpR, n, hn⟩ := hm.2.2 hp
    obtain ⟨r, hr, hre⟩ := ExistsRoundCodimDrop.mem_spanIn_singleton_iff.1 hn
    refine ⟨hiR p hpR, n, ?_⟩
    rw [← map_pow, hre, map_mul]; exact mul_mem_spanIn (hiR r hr) rfl
  have hlamM : lam ∈ monomials (pullback C.space C.F.π) R := by
    have h1 := mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R hRX
    refine ⟨h1.1, h1.2.1, ?_⟩
    rw [L.idls.pull_self C.F.var C.F.idl hRX]; exact h1.2.2
  have hTm : i '' (Jm * ({g₀} : Set B.K)) * ({lam} ∪ i '' (Jm * Jm * ({g₀ ^ M} : Set B.K))) ⊆ monomials (pullback C.space C.F.π) R := by
    rintro _ ⟨_, ⟨x', ⟨a, ha, g', hg', rfl⟩, rfl⟩, y, hy, rfl⟩
    have hx : i (a * g') ∈ monomials (pullback C.space C.F.π) R :=
      hmap _ (mul_mem_monomials ha.2 (by rw [Set.mem_singleton_iff.1 hg']; exact hg₀m))
    rcases hy with hy | ⟨_, ⟨_, ⟨a1, ha1, b1, hb1, rfl⟩, gm, hgm, rfl⟩, rfl⟩
    · rw [Set.mem_singleton_iff.1 hy]; exact mul_mem_monomials hx hlamM
    · exact mul_mem_monomials hx (hmap _ (mul_mem_monomials (mul_mem_monomials ha1.2 hb1.2)
        (by rw [Set.mem_singleton_iff.1 hgm]; exact pow_mem_monomials hπR₀ hg₀m M)))
  refine Cc.lb.mono hone.1 hsl.1 hw hR hS hdom hTm ?_
  rw [L.idls.pull_self C.F.var hsl.1.1 hRX, hslR]
  exact (L.icl.span (R := R) (I := _)).2.1

theorem existsNullCubeLocalizationWithTube (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (hC1 : ExistsCubeOneVariable k) (hJJ : JacobianIdealStrictlyStable k) (hJJi : FittingIdealTorusInvariant k)
    (hJJloc : FittingIdealIndependentOfPresentation k) (hJm : JacobianIdealMonomialAtGood k) (hGD : GoodDescendsAlongCube k) : ExistsNullCubeLocalizationWithTube k := by
  intro e s δ B D M M₀ N₁ hG _hKT hpow _hM hN
  obtain ⟨C, i, lam, hcube⟩ := hC1 B N₁ hN
  have hSI := hJJ B.K e s δ D hG B.F B.c
  have hcos : IsCosupportedIn B.space (jacobianIdeal (K := B.K) δ D) (pullback B.F.X B.F.π) := by
    intro R hR f hf
    have hfR : f ∈ B.F.π R := by rwa [L.idls.pull_self B.F.var B.F.idl hR] at hf
    refine ⟨(L.idls.at_pt (isOpenIn_self L.var B.F.var) B.F.idl hR).1 hfR, M₀, mem_spanIn_of_mem ?_⟩
    exact hpow R hR (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M₀)
  have hJst : B.IsStable (jacobianIdeal (K := B.K) δ D) := by
    refine ⟨⟨hSI.1, hJJi B.K e s δ D hG B.F, hcos⟩, fun m hm R hR p hp f hf d => ?_⟩
    have h1 := hSI.2 R hR p (Or.inr ⟨m, hm, hp⟩) f hf d
    exact (L.icl.span (R := R) (I := jacobianIdeal (K := B.K) δ D R)).2.2.1 (mem_spanIn_of_mem h1)
  have hops := (Cc.see.st B).2.2
  have hπst : B.IsStable B.F.π := (Cc.see.st B).2.1
  have hgst : B.IsStable (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M)) :=
    (hops _ _ ((hops _ _ hJst hJst).2.2 2) ((hops _ _ hπst hπst).2.2 M)).1
  have hhst : B.IsStable (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π) := (hops _ _ hJst hπst).1
  have hopsC := (Cc.see.st C).2.2
  have hgC := isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hgst
  have hlamC := isStable_principalIdeal_of_isCubeOneVariable Fm hcube
  have hhC := isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hhst
  have haddC := (hopsC _ _ hlamC hgC).2.1
  have hsl := (hopsC _ _ hhC haddC).1
  have hVeq : {R ∈ normalizedBlowup C.space (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))) |
        lam ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R} =
      {R ∈ normalizedBlowup C.F.X (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
        (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))) |
        pullback C.F.X (principalIdeal lam) R ⊆ pullback C.F.X (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))) R} := by
    ext R
    refine ⟨fun ⟨hz, hl⟩ => ⟨hz, ?_⟩, fun ⟨hz, hl⟩ => ⟨hz, ?_⟩⟩
    · have hz' := hz
      obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
      have hzl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
      rw [pullback_eq_of_isDeterminedNear L.idls C.F.var hR' hzl hd (isDeterminedNear_principalIdeal _ _ _)]
      exact spanIn_subset_of_subset (S := Submodule.span R _) (Set.singleton_subset_iff.2 hl)
    · have hz' := hz
      obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
      have hzl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
      rw [pullback_eq_of_isDeterminedNear L.idls C.F.var hR' hzl hd (isDeterminedNear_principalIdeal _ _ _)] at hl
      exact hl (mem_spanIn_of_mem rfl)
  obtain ⟨hVo, hVi, hVt⟩ := Cc.cn.opens hsl.1 hgC.1 hlamC.1 _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  rw [← hVeq] at hVo hVi hVt
  obtain ⟨F', c', hX', hloc, hpp⟩ := Fm.locEx C _ _ hsl hVo ⟨⊤, hVt⟩ hVi
  have hprin : ∀ z ∈ normalizedBlowup C.space (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
      (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))),
      IsPrincipalAt (pullback C.space (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D))) z := by
    intro z hz
    have hz' := hz
    obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
    have hzl : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
    have hE := isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl
    obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeOneVariable hcube R' hR'
    have h₀' := dominates_trans hd h₀
    have h1 := (L.normalizedBlowup.var C.F.var hsl.1.1).2.2.1 z hz
    obtain ⟨hph, -⟩ := (Cc.cn.pr_mul hsl.1 hhC.1 haddC.1 hz).1 h1
    have e1 : pullback C.space (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π)) z =
        pullback C.space (mulIdeal (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D)) (pullbackIdeal i B.space B.F.π)) z := by
      rw [pullback_eq_of_isDeterminedNear L.idls C.F.var hR' hzl hd (hE _),
        pullback_eq_of_isDeterminedNear L.idls C.F.var hR' hzl hd (isDeterminedNear_mulIdeal (hE _) (hE _)), pullbackIdeal_mulIdeal L.var B.F.var hR₀ hzl h₀']
    have hph' : IsPrincipalAt (pullback C.space (mulIdeal (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D)) (pullbackIdeal i B.space B.F.π))) z := by
      unfold IsPrincipalAt at hph ⊢; rwa [← e1]
    exact ((Cc.cn.pr_mul hsl.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hJst).1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hπst).1 hz).1 hph').1
  have hFnbl : ∀ R ∈ F'.X, R ∈ normalizedBlowup C.space (mulIdeal (pullbackIdeal i B.space (mulIdeal (jacobianIdeal (K := B.K) δ D) B.F.π))
      (addIdeal (principalIdeal lam) (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal (K := B.K) δ D) 2) (powIdeal B.F.π M))))) := by
    intro R hR; rw [hX'] at hR; exact hR.1
  refine ⟨C, i, lam, _, F', c', hcube, hsl, hloc, hpp, hX', fun z hz => hprin z (hFnbl z hz), ?_,
    mem_tube_of_lt_idealNorm L Fm Cc hcube hpow hsl hgC hhC haddC hlamC hloc hX', isLogRefinement_oneIdeal_of_isStable L Fm Cc hGD hJm hG hcube hsl⟩
  have hpt : ∀ R : {R // R ∈ F'.X}, _ := fun R =>
    exists_chart_nullChartSubalgebra_le (M := M) L hJJloc hG hcube hJst.1.1 hX' R.2 (hprin R.1 (hFnbl R.1 R.2))
  choose q l θ g σv ϖ hok using hpt
  let U : {R // R ∈ F'.X} → BirationalSpace k C.K := fun R => {R' ∈ F'.X | nullChartSubalgebra k δ D M N₁ i (θ R)
    (((jacobianAt δ (θ R) (g R)).submatrix id (fun a => σv R (Sum.inl a))).det) (ϖ R) lam ≤ R'}
  have hUo : ∀ R, IsOpenIn (U R) F'.X := fun R => (L.var.above F'.var (nullChartSubalgebra_fg L i (hok R).1.1 _ _ _)).1
  obtain ⟨S, hSf, hS⟩ := L.var.subcover U F'.var hUo
  let rep : Fin hSf.toFinset.card → {R // R ∈ F'.X} := fun t => (hSf.toFinset.equivFin.symm t).1
  refine ⟨Fin hSf.toFinset.card, inferInstance, fun t => q (rep t), fun t => l (rep t), fun t => θ (rep t),
    fun t => g (rep t), fun t => σv (rep t), fun t => ϖ (rep t), fun t => (hok (rep t)).1, ?_⟩
  intro R hR
  have hRU : R ∈ ⋃ x, U x := Set.mem_iUnion.2 ⟨⟨R, hR⟩, hR, (hok ⟨R, hR⟩).2⟩
  rw [hS] at hRU
  obtain ⟨x, hxS, hRx⟩ := Set.mem_iUnion₂.1 hRU
  have hrep : rep (hSf.toFinset.equivFin ⟨x, hSf.mem_toFinset.2 hxS⟩) = x := by
    simp only [rep, Equiv.symm_apply_apply]
  obtain ⟨t, ht⟩ : ∃ t, rep t = x := ⟨_, hrep⟩
  refine ⟨t, ?_⟩
  subst ht
  have hRn : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsNormal R := L.localResolutionHypotheses.nn C.K _ _ R (hFnbl R hR)
  exact mem_spec_of_le L F'.var (hok (rep t)).1.2.2.2.2.2.2.2.2.2.2 hR (isLocalSubalgebra_of_mem_normalizedBlowup L.base (hFnbl R hR))
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties.normalization_le L.base hRx.2 hRn)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.NullCubeLocalization
