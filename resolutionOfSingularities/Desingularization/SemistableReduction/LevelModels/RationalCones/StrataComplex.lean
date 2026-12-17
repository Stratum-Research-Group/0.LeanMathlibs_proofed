import Desingularization.SemistableReduction.LevelModels.RationalCones.MonomialForm
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem not_isUnitIn_of_isBoundaryComponent {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} {ϖ : K}
    (hϖ : ∀ R ∈ V, Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback X π₀ R) = Desingularization.LogRegularModels.radical R {ϖ}) {ξ : Subalgebra k K} (hξV : ξ ∈ V)
    (hc : IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ) : ¬ Desingularization.LogRegularModels.IsUnitIn ξ ϖ := by
  rintro ⟨h1, h2, h3⟩
  obtain ⟨-, g, hg, hgu, -⟩ := hc
  have one_rad : (1 : K) ∈ Desingularization.LogRegularModels.radical ξ {ϖ} := by
    refine ⟨ξ.one_mem, 1, ?_⟩
    rw [pow_one]; unfold Desingularization.LogRegularModels.spanIn
    have e : (1 : K) = (⟨ϖ⁻¹, h3⟩ : ξ) • ϖ := by
      rw [Subalgebra.smul_def]; exact (inv_mul_cancel₀ h2).symm
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  rw [← hϖ ξ hξV] at one_rad
  obtain ⟨n, hn⟩ := one_rad.2
  rw [one_pow] at hn
  obtain ⟨-, n', hn'⟩ := OrderLattices.spanIn_subset_radical hg.1 hg.2.2 hn
  rw [one_pow] at hn'
  unfold Desingularization.LogRegularModels.spanIn at hn'
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn'
  rw [Subalgebra.smul_def] at ha
  apply hgu
  refine ⟨hg.1, hg.2.1, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha]; exact a.2

theorem ord_pos_of_isBoundaryComponent (hT : LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} (hG : IsGoodModelOver X π₀ V) {ϖ : K}
    (hϖ : ∀ R ∈ V, Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback X π₀ R) = Desingularization.LogRegularModels.radical R {ϖ}) (hϖm : ∀ R ∈ V, ϖ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R)
    {ξ : Subalgebra k K} (hξV : ξ ∈ V) (hc : IsBoundaryComponent (Desingularization.LogRegularModels.pullback X π₀) ξ) : 0 < ord (Desingularization.LogRegularModels.pullback X π₀) ξ ϖ := by
  obtain ⟨h, -⟩ := hT.ordF K (Desingularization.LogRegularModels.pullback X π₀) ξ (OrderLattices.isPoint_of_mem hG.2.2.1 hξV) hc
  obtain ⟨-, -, h0, hz⟩ := h ϖ (hϖm ξ hξV) ϖ (hϖm ξ hξV)
  exact lt_of_le_of_ne h0 fun e => not_isUnitIn_of_isBoundaryComponent hϖ hξV hc (hz.1 e.symm)

theorem exists_isConicalPolyhedralComplex_strata (hT : LocalToricStructure k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K}
    (hG : IsGoodModelOver X π₀ V) (ϖ : K) (hϖ : ∀ R ∈ V, Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback X π₀ R) = Desingularization.LogRegularModels.radical R {ϖ})
    (hϖm : ∀ R ∈ V, ϖ ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) :
    ∃ (n : ℕ) (st : Fin n → Subalgebra k K) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (ev : (j : Fin n) → K → ((Fin (r j) → ℤ) →+ ℤ)),
      Function.Injective st ∧
      Set.range st = {η | η ∈ strata V (Desingularization.LogRegularModels.pullback X π₀) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn η ϖ} ∧
      IsConicalPolyhedralComplex n r Vc ℓ le gm ∧
      (∀ j j', le j' j ↔ st j ≤ st j') ∧
      (∀ j, (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) (st j), ∀ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) (st j),
          ev j (m * m') = ev j m + ev j m' ∧ (ev j m = ev j m' ↔ Desingularization.LogRegularModels.IsUnitIn (st j) (m / m'))) ∧
        (∀ φ, ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) (st j), ∃ m' ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) (st j), φ = ev j m - ev j m') ∧
        (∀ φ, (∀ v ∈ Vc j, 0 ≤ φ v) ↔ ∃ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) (st j), ev j m = φ)) ∧
      (∀ j, ℓ j = ev j ϖ) ∧
      (∀ j j', le j' j → ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) (st j), ∀ x, ev j m (gm j' j x) = ev j' m x) := by
  classical
  have hfin : {η | η ∈ strata V (Desingularization.LogRegularModels.pullback X π₀) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn η ϖ}.Finite :=
    (hT.strata K X π₀ V hG).subset (fun η h => h.1)
  let eqv : Fin hfin.toFinset.card ≃ hfin.toFinset := hfin.toFinset.equivFin.symm
  let st : Fin hfin.toFinset.card → Subalgebra k K := fun j => (eqv j).1
  have hst : ∀ j, st j ∈ V ∧ IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) (st j) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn (st j) ϖ := fun j => by
    have := hfin.mem_toFinset.1 (eqv j).2
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hinj : Function.Injective st := fun a b h => eqv.injective (Subtype.ext h)
  have hrange : Set.range st = {η | η ∈ strata V (Desingularization.LogRegularModels.pullback X π₀) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn η ϖ} := by
    ext η; constructor
    · rintro ⟨j, rfl⟩; exact hfin.mem_toFinset.1 (eqv j).2
    · intro h; exact ⟨eqv.symm ⟨η, hfin.mem_toFinset.2 h⟩, by simp [st]⟩
  letI ft : ∀ j, Fintype (components V (Desingularization.LogRegularModels.pullback X π₀) (st j)) := fun j => (hT.fin K X π₀ V hG _ (hst j).1).fintype
  have hc : ∀ j, ∃ (r : ℕ) (E : monomialLattice V (Desingularization.LogRegularModels.pullback X π₀) (st j) ≃+ ((Fin r → ℤ) →+ ℤ))
      (w : components V (Desingularization.LogRegularModels.pullback X π₀) (st j) → Fin r → ℤ),
      ∀ l ξ, E l (w ξ) = (l : components V (Desingularization.LogRegularModels.pullback X π₀) (st j) → ℤ) ξ := fun j => exists_addEquiv_forms_eval _
  choose r E w hE using hc
  have hcell := fun j => monomialForm_spec_of_isGoodModelOver hT hI hG (hst j).1 (E j) (w j) (hE j)
  have hg : ∀ j' j (h : st j ≤ st j'), ∃ gm : (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ),
      (∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) (st j), ∀ x, monomialForm (E j) m (gm x) = monomialForm (E j') m x) ∧ Function.Injective gm ∧
      (∀ (x : Fin (r j) → ℤ) (a : ℤ), a ≠ 0 → (∃ y, gm y = a • x) → ∃ y, gm y = x) ∧
      ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) (st j'), gm (w j' ξ) = w j ⟨ξ.1, ξ.2.1, le_trans h ξ.2.2.1, ξ.2.2.2⟩ :=
    fun j' j h => exists_injective_monomialForm_comparison_of_le hT hI hG (hst j).1 (hst j').1 h (E j) (w j) (hE j) (E j') (w j') (hE j')
  let gm : (j' j : Fin hfin.toFinset.card) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ) :=
    fun j' j => if h : st j ≤ st j' then (hg j' j h).choose else 0
  have hgm : ∀ j' j (h : st j ≤ st j'), gm j' j = (hg j' j h).choose := fun j' j h => dif_pos h
  have himg : ∀ j' j (h : st j ≤ st j'),
      (Finset.univ.image (w j')).image (gm j' j) = faceGenerators (w j) (st j') := by
    intro j' j h
    rw [hgm j' j h, Finset.image_image, faceGenerators_eq_image h]
    congr 1; funext ξ; exact (hg j' j h).choose_spec.2.2.2 ξ
  refine ⟨hfin.toFinset.card, st, r, fun j => Finset.univ.image (w j), fun j => monomialForm (E j) ϖ,
    fun j' j => st j ≤ st j', gm, fun j => monomialForm (E j), hinj, hrange,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun j j' => Iff.rfl, ?_, fun j => rfl, ?_⟩
  · intro i v hv
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hv
    show 0 < monomialForm (E i) ϖ (w i ξ)
    rw [(hcell i).1 ϖ (hϖm _ (hst i).1) ξ]
    exact ord_pos_of_isBoundaryComponent hT hG hϖ hϖm ξ.2.1 ξ.2.2.2
  · intro j i h; rw [hgm j i h]; exact (hg j i h).choose_spec.2.1
  · intro j i h; rw [hgm j i h]; exact (hg j i h).choose_spec.2.2.1
  · intro j i h
    rw [himg j i h]
    exact isFaceOf_faceGenerators hT hG (hst i).1 (hst j).1 h (monomialForm (E i)) (w i) (hcell i).1 (hcell i).2.2.2
  · intro j i h v _
    show monomialForm (E i) ϖ (gm j i v) = monomialForm (E j) ϖ v
    rw [hgm j i h]; exact (hg j i h).choose_spec.1 ϖ (hϖm _ (hst i).1) v
  · intro i F hne hF
    obtain ⟨η', hη', hle, hs, hcf⟩ :=
      exists_isStratumPoint_faceGenerators_eq_of_isFaceOf hT hG (hst i).1 (monomialForm (E i)) (w i) (hcell i).1 (hcell i).2.2.2 F hF
    have hnu : ¬ Desingularization.LogRegularModels.IsUnitIn η' ϖ := by
      intro hu
      obtain ⟨v, hv⟩ := hne
      rw [← hcf, mem_faceGenerators] at hv
      obtain ⟨ξ, hξ, -⟩ := hv
      exact not_isUnitIn_of_isBoundaryComponent hϖ ξ.2.1 ξ.2.2.2 (OrderLattices.isUnitIn_of_le hξ hu)
    have hmem : η' ∈ {η | η ∈ strata V (Desingularization.LogRegularModels.pullback X π₀) ∧ ¬ Desingularization.LogRegularModels.IsUnitIn η ϖ} := ⟨⟨hη', hs⟩, hnu⟩
    rw [← hrange] at hmem
    obtain ⟨j, hj⟩ := hmem
    have hij : st i ≤ st j := hj ▸ hle
    refine ⟨j, hij, ?_⟩
    rw [himg j i hij, hj]; exact hcf
  · intro j j' i h h' he
    rw [himg j i h, himg j' i h'] at he
    exact hinj (eq_of_faceGenerators_eq hT hG (hst i).1 (hst j).1 (hst j').1 h h' (hst j).2.1 (hst j').2.1
      (monomialForm (E i)) (w i) (hcell i).1 he)
  · intro a j i hkj hji
    refine ⟨le_trans hji hkj, ?_⟩
    intro v hv
    obtain ⟨ξ, -, rfl⟩ := Finset.mem_image.1 hv
    rw [hgm a i (le_trans hji hkj), hgm a j hkj, hgm j i hji, (hg a i (le_trans hji hkj)).choose_spec.2.2.2 ξ,
      (hg a j hkj).choose_spec.2.2.2 ξ, (hg j i hji).choose_spec.2.2.2]
  · intro j
    refine ⟨(hcell j).2.1, (hcell j).2.2.1, fun φ => ?_⟩
    rw [← (hcell j).2.2.2 φ]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  · intro j j' h m hm x
    rw [hgm j' j h]; exact (hg j' j h).choose_spec.1 m hm x
end

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
