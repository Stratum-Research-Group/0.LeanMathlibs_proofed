import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartRefinementMonomial
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuesMulIndependent_restrictValuation_iff {K : IntermediateField k Ω} {m : ℕ} (x : Fin m → K) :
    ValuesMulIndependent k (restrictValuation w K) x ↔ ValuesMulIndependent k w (fun i => (x i : Ω)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (Subtype.ext h), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun i h => h1 i (by simp [h]), h2⟩

theorem residuesAlgebraicIndependent_restrictValuation_iff {K : IntermediateField k Ω} {m : ℕ} (W : Fin m → K) :
    ResiduesAlgebraicIndependent k (restrictValuation w K) W ↔ ResiduesAlgebraicIndependent k w (fun i => (W i : Ω)) := by
  have key : ∀ P : MvPolynomial (Fin m) k, ((MvPolynomial.aeval W P : K) : Ω) =
      MvPolynomial.aeval (fun i => (W i : Ω)) P := fun P =>
    DFunLike.congr_fun (MvPolynomial.comp_aeval W K.val) P
  have key' : ∀ P : MvPolynomial (Fin m) k, restrictValuation w K (MvPolynomial.aeval W P) =
      w (MvPolynomial.aeval (fun i => (W i : Ω)) P) := fun P => congrArg w (key P)
  constructor
  · intro h P hP hP'
    rw [← key']
    exact h P hP hP'
  · intro h P hP hP'
    have := h P hP hP'
    rw [← key'] at this
    exact this

namespace ResidueSeparability

theorem valuesMulIndependent_zero {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) :
    ValuesMulIndependent k v (Fin.elim0 : Fin 0 → K) :=
  ⟨fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0⟩

theorem residuesAlgebraicIndependent_zero {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) :
    ResiduesAlgebraicIndependent k v (Fin.elim0 : Fin 0 → K) := by
  rintro P - ⟨d, hd⟩
  have hd0 : d = 0 := Subsingleton.elim _ _
  subst hd0
  rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.aeval_C]
  rw [← MvPolynomial.constantCoeff_eq] at hd
  exact hd

end ResidueSeparability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ResidueSeparability

theorem le_rationalRank (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} {x : Fin m → Ω}
    (hx : ∀ i, x i ∈ K) (h : ValuesMulIndependent k w x) : m ≤ rationalRank k (restrictValuation w K) := by
  obtain ⟨hb, -, -⟩ := hA K hK hw
  exact le_csSup hb ⟨fun i => ⟨x i, hx i⟩, (valuesMulIndependent_restrictValuation_iff _).2 h⟩

theorem le_residueTrdeg (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) {m : ℕ} {W : Fin m → Ω}
    (hW : ∀ i, W i ∈ K) (h : ResiduesAlgebraicIndependent k w W) : m ≤ residueTrdeg k (restrictValuation w K) := by
  obtain ⟨-, hb, -⟩ := hA K hK hw
  exact le_csSup hb ⟨fun i => ⟨W i, hW i⟩, (residuesAlgebraicIndependent_restrictValuation_iff _).2 h⟩

theorem exists_valuesMulIndependent (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) :
    ∃ x : Fin (rationalRank k (restrictValuation w K)) → Ω, (∀ i, x i ∈ K ∧ w (x i) < 1) ∧ ValuesMulIndependent k w x := by
  classical
  obtain ⟨hb, -, -⟩ := hA K hK hw
  obtain ⟨x, hx⟩ : rationalRank k (restrictValuation w K) ∈ {m | ∃ x : Fin m → K, ValuesMulIndependent k (restrictValuation w K) x} :=
    Nat.sSup_mem ⟨0, Fin.elim0, valuesMulIndependent_zero _⟩ hb
  rw [valuesMulIndependent_restrictValuation_iff] at hx
  have ne1 : ∀ i, w (x i : Ω) ≠ 1 := by
    intro i h
    have := hx.2 (Pi.single i 1) 1 one_ne_zero (by
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp [h, Valuation.comap_apply])
    simpa using congrFun this i
  refine ⟨fun i => if w (x i : Ω) < 1 then (x i : Ω) else (x i : Ω)⁻¹, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only; split_ifs
    · exact (x i).2
    · exact inv_mem (x i).2
  · dsimp only; split_ifs with h
    · exact h
    · rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.mp h) (ne1 i).symm)
  · intro i; dsimp only; split_ifs
    · exact hx.1 i
    · exact inv_ne_zero (hx.1 i)
  · intro a γ hγ ha
    have hε := hx.2 (fun i => if w (x i : Ω) < 1 then a i else -a i) γ hγ (by
      refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) ha
      dsimp only; split_ifs <;> simp [map_inv₀, inv_zpow'])
    funext i
    have := congrFun hε i
    simp only [Pi.zero_apply] at this ⊢
    split_ifs at this <;> omega

theorem exists_residuesAlgebraicIndependent (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w)
    {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) :
    ∃ W : Fin (residueTrdeg k (restrictValuation w K)) → Ω, (∀ i, W i ∈ K) ∧ ResiduesAlgebraicIndependent k w W := by
  obtain ⟨-, hb, -⟩ := hA K hK hw
  obtain ⟨W, hW⟩ : residueTrdeg k (restrictValuation w K) ∈ {m | ∃ W : Fin m → K, ResiduesAlgebraicIndependent k (restrictValuation w K) W} :=
    Nat.sSup_mem ⟨0, Fin.elim0, residuesAlgebraicIndependent_zero _⟩ hb
  exact ⟨fun i => W i, fun i => (W i).2, (residuesAlgebraicIndependent_restrictValuation_iff W).1 hW⟩

theorem rationalRank_le_and_residueTrdeg_le_of_le (hw : (∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω w)
    {l K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K) (h : l ≤ K) :
    rationalRank k (restrictValuation w l) ≤ rationalRank k (restrictValuation w K) ∧ residueTrdeg k (restrictValuation w l) ≤ residueTrdeg k (restrictValuation w K) := by
  obtain ⟨hb1, hb2, -⟩ := hA K hK hw
  constructor
  · refine csSup_le_csSup hb1 ⟨0, Fin.elim0, valuesMulIndependent_zero _⟩ ?_
    rintro m ⟨x, hx⟩
    exact ⟨fun i => ⟨x i, h (x i).2⟩, (valuesMulIndependent_restrictValuation_iff _).2 ((valuesMulIndependent_restrictValuation_iff x).1 hx)⟩
  · refine csSup_le_csSup hb2 ⟨0, Fin.elim0, residuesAlgebraicIndependent_zero _⟩ ?_
    rintro m ⟨W, hW⟩
    exact ⟨fun i => ⟨W i, h (W i).2⟩, (residuesAlgebraicIndependent_restrictValuation_iff _).2 ((residuesAlgebraicIndependent_restrictValuation_iff W).1 hW)⟩

theorem trdeg_sup_adjoin_of_transcendental {l : IntermediateField k Ω} {T : Ω} (h : Transcendental l T) :
    Algebra.trdeg k (l ⊔ k⟮T⟯ : IntermediateField k Ω) = Algebra.trdeg k l + 1 := by
  set E := (l ⊔ k⟮T⟯ : IntermediateField k Ω) with hE
  have hle : l ≤ E := le_sup_left
  have hT : T ∈ E := (le_sup_right : k⟮T⟯ ≤ E) (mem_adjoin_simple_self k T)
  let _ : Algebra l E := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l E := (faithfulSMul_iff_algebraMap_injective l E).2 (algebraMap l E).injective
  let φ : E →ₐ[l] Ω := { E.val.toRingHom with commutes' := fun _ => rfl }
  have hφ : Function.Injective φ := Subtype.val_injective
  let T' : E := ⟨T, hT⟩
  have hsub : ∀ z ∈ E, z ∈ IntermediateField.adjoin l ({T} : Set Ω) := by
    intro z hz
    have : E ≤ (IntermediateField.adjoin l ({T} : Set Ω)).restrictScalars k := by
      refine sup_le (fun x hx => ?_) ?_
      · exact (IntermediateField.adjoin l ({T} : Set Ω)).algebraMap_mem ⟨x, hx⟩
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact mem_adjoin_simple_self l T
    exact this hz
  have hmap : (Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')).map φ =
      Algebra.adjoin l ({T} : Set Ω) := by
    rw [AlgHom.map_adjoin, Set.range_const, Set.image_singleton]; rfl
  have hbasis : IsTranscendenceBasis l (fun _ : PUnit.{u+1} => T') := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨algebraicIndependent_unique_type_iff.2 fun ha => h (ha.algHom φ), ⟨fun e => ?_⟩⟩
    obtain ⟨r, hr, s, hs, hrs⟩ := IntermediateField.mem_adjoin_iff_div.1 (hsub e e.2)
    rw [← hmap] at hr hs
    obtain ⟨r', hr', rfl⟩ := Subalgebra.mem_map.mp hr
    obtain ⟨s', hs', rfl⟩ := Subalgebra.mem_map.mp hs
    by_cases hs0 : s' = 0
    · have : e = 0 := hφ (by rw [map_zero]; show (e : Ω) = 0; rw [hrs, hs0, map_zero, div_zero])
      rw [this]; exact isAlgebraic_zero
    refine ⟨C ⟨s', hs'⟩ * X - C ⟨r', hr'⟩, fun hp => hs0 ?_, ?_⟩
    · have := congrArg (fun q => q.coeff 1) hp
      have h1 := (by simpa [coeff_C] using this :
        (⟨s', hs'⟩ : Algebra.adjoin l (Set.range fun _ : PUnit.{u+1} => T')) = 0)
      exact congrArg Subtype.val h1
    · apply hφ
      have hs0' : φ s' ≠ 0 := fun h0 => hs0 (hφ (by rw [h0, map_zero]))
      have he : φ e = φ r' / φ s' := hrs
      simp only [map_sub, map_mul, aeval_X, aeval_C, map_zero]
      show φ s' * φ e - φ r' = 0
      rw [he, mul_div_cancel₀ _ hs0', sub_self]
  rw [← trdeg_add_eq k l (A := E), ← hbasis.cardinalMk_eq_trdeg]
  simp

theorem trdeg_eq_of_isIntegral {l K : IntermediateField k Ω} (hle : l ≤ K) (h : ∀ a ∈ K, IsIntegral l a) :
    Algebra.trdeg k l = Algebra.trdeg k K := by
  let _ : Algebra l K := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower k l K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul l K := (faithfulSMul_iff_algebraMap_injective l K).2 (algebraMap l K).injective
  let φ : K →ₐ[l] Ω := { K.val.toRingHom with commutes' := fun _ => rfl }
  have : Algebra.IsAlgebraic l K :=
    ⟨fun x => ((isIntegral_algHom_iff φ Subtype.val_injective).1 (h x x.2)).isAlgebraic⟩
  rw [← trdeg_add_eq k l (A := K), (trdeg_eq_zero : Algebra.trdeg l K = 0), add_zero]

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
