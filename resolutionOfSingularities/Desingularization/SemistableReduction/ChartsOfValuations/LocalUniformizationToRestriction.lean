import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.CenterLocalizationBasics
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.MonomialLocalization

theorem localUniformizationToRestrict_of_chartIsRegularLocalRing {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hC : ChartIsRegularLocalRing k Ω w) : LocalUniformizationToRestrict k Ω w := by
  classical
  intro K hK hE A' hfg hfr hle Ψ' h0
  set A : Subalgebra k Ω := A'.map K.val with hA
  have hAaff : IsAffineModel w K A := by
    refine ⟨hfg.map _, fun f hf => ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
    · obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
      exact hle g hg
    · obtain ⟨g, h, -, e⟩ := IsFractionRing.div_surjective (A := A') (⟨f, hf⟩ : K)
      refine ⟨((g : A') : K), coe_mem_map_val_iff.2 g.2, ((h : A') : K), coe_mem_map_val_iff.2 h.2, ?_⟩
      have := congrArg Subtype.val e
      simp only [IntermediateField.coe_div] at this
      rw [← this]; rfl
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact K.div_mem (map_val_le_toSubalgebra _ hg) (map_val_le_toSubalgebra _ hh)
  let Ψ : Finset Ω := Ψ'.map (Function.Embedding.subtype _)
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    obtain ⟨ψ', hψ', rfl⟩ := Finset.mem_map.1 hψ
    refine ⟨ψ'.2, fun h => h0 ?_⟩
    have : ψ' = 0 := Subtype.ext h
    rwa [this] at hψ'
  obtain ⟨C, hDO, hSees⟩ := hE A hAaff Ψ hΨ
  obtain ⟨hRLR, hdimC, hmaxC⟩ := hC K C
  have hRK : C.R ≤ K.toSubalgebra := fun f hf => C.mem_field_of_mem_localRing hf
  set R' : Subalgebra k K := C.R.comap K.val with hR'
  have hmapR : R'.map K.val = C.R := map_comap_val_of_le hRK
  let e : R' ≃ₐ[k] C.R :=
    (Subalgebra.equivMapOfInjective R' K.val val_injective).trans (Subalgebra.equivOfEq _ _ hmapR)
  have hr := C.r_eq
  have hs := C.s_eq
  let x : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → R' := fun i =>
    ⟨⟨C.x (Fin.cast hr.symm i), C.mem_field_of_mem_localRing (C.x_mem _).1⟩, (C.x_mem _).1⟩
  let y : Fin C.c → R' := fun j => ⟨⟨C.y j, C.mem_field_of_mem_localRing (C.y_mem j).1⟩, (C.y_mem j).1⟩
  let W : Fin (Desingularization.residueTrdeg k (Desingularization.restrict w K)) → R' := fun l =>
    ⟨⟨C.W (Fin.cast hs.symm l), C.mem_field_of_mem_localRing (C.W_mem _)⟩, C.W_mem _⟩
  have hmonoR : ∀ ψ : K, C.IsMonomial (ψ : Ω) → Desingularization.IsUnitTimesMonomial R' x ψ := by
    rintro ψ ⟨u, hu, hu1, a, hψ⟩
    refine isMonomial_of_eq_unit_mul_prod x (by rw [hmapR]; exact hu) hu1 (by rw [hmapR]; exact C.inv_mem hu hu1)
      (fun i => a (Fin.cast hr.symm i)) ψ ?_
    rw [hψ]
    congr 1
    exact (prod_fin_cast hr (fun j => C.x j ^ a j)).symm
  have hreg : IsRegularLocalRing R' := IsRegularLocalRing.of_ringEquiv e.toRingEquiv.symm
  have hEss : Algebra.EssFiniteType k R' := by
    refine (Algebra.EssFiniteType.iff_of_algEquiv e).2 ?_
    obtain ⟨B₀, hB₀, hRB₀⟩ := C.exists_isAffineModel_localRing_eq
    rw [hRB₀]
    exact essFiniteType_localizationAtCenterSubalgebra hB₀.1
  have hfrR : IsFractionRing R' K := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, h0, hf⟩ := C.exists_eq_div f.2
    exact ⟨⟨g, C.mem_field_of_mem_localRing hg⟩, hg, ⟨h, C.mem_field_of_mem_localRing hh⟩, hh, fun e => h0 (congrArg Subtype.val e),
      Subtype.ext (by simp [hf])⟩
  have hmaxR : ∀ f : R', f ∈ IsLocalRing.maximalIdeal R' ↔ Desingularization.restrict w K f < 1 := by
    intro f
    have := hmaxC (e.toRingEquiv f)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] at this
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact this
  have hspanR : Ideal.span (Set.range (Fin.append x y)) = IsLocalRing.maximalIdeal R' := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmaxR _).2 ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact (C.x_mem _).2
      · simp only [Fin.append_right]; exact (C.y_mem _).2
    · intro f hf
      obtain ⟨a, b, ha, hb, hfab⟩ := C.max_eq ((f : K) : Ω) f.2 ((hmaxR f).1 hf)
      refine (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨Fin.append (fun i => ⟨⟨a (Fin.cast hr.symm i), C.mem_field_of_mem_localRing (ha _)⟩, ha _⟩)
          (fun j => ⟨⟨b j, C.mem_field_of_mem_localRing (hb j)⟩, hb j⟩), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, smul_eq_mul]
      push_cast
      rw [hfab, sum_fin_cast hr (fun i => a i * C.x i)]
  have hdimR : ringKrullDim R' = ((Desingularization.rationalRank (Desingularization.restrict w K) + C.c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, hdimC, hr]
  have hRM : Desingularization.IsRegularLocalModel (Desingularization.restrict w K) R' (Fin.append x y) :=
    ⟨hreg, hEss, hfrR, fun f => C.valuation_le_one f.2, hmaxR, hspanR, hdimR⟩
  have hxI : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) (fun i => (x i : K)) :=
    (valIndep_restr _).2 (prop_fin_cast hr (fun n x => Desingularization.MultiplicativelyIndependentValues w x) C.x C.valIndep)
  have hWI : Desingularization.AlgebraicIndependentResidues k (Desingularization.restrict w K) (fun i => (W i : K)) :=
    (resIndep_restr _).2 (prop_fin_cast hs (fun n x => Desingularization.AlgebraicIndependentResidues k w x) C.W C.resIndep)
  have hAR : A' ≤ R' := fun f hf => hDO.1 (coe_mem_map_val_iff.2 hf)
  obtain ⟨B₀, hB₀, hRB₀⟩ := C.exists_isAffineModel_localRing_eq
  obtain ⟨t, ht⟩ := hB₀.1
  have htR : ∀ g ∈ t, g ∈ C.R := fun g hg => by
    rw [hRB₀]; exact le_localizationAtCenterSubalgebra B₀ (ht ▸ Algebra.subset_adjoin hg)
  have key : ∀ u : Finset Ω, (∀ g ∈ u, g ∈ C.R) → ∃ b ∈ A, C.IsMonomial b ∧ ∀ g ∈ u, g * b ∈ A := by
    intro u
    refine Finset.induction_on u (fun _ => ⟨1, one_mem _, C.isMonomial_one, by simp⟩) ?_
    intro g u _ ih hmem
    obtain ⟨b₁, hb₁A, hb₁M, hb₁⟩ := ih fun g' h => hmem g' (Finset.mem_insert_of_mem h)
    obtain ⟨b₂, hb₂A, hb₂M, hb₂⟩ := hDO.2 g (hmem g (Finset.mem_insert_self _ _))
    refine ⟨b₁ * b₂, mul_mem hb₁A hb₂A, hb₁M.mul hb₂M, fun g' hg' => ?_⟩
    rcases Finset.mem_insert.1 hg' with rfl | hg'
    · rw [show g' * (b₁ * b₂) = g' * b₂ * b₁ by ring]; exact mul_mem hb₂ hb₁A
    · rw [show g' * (b₁ * b₂) = g' * b₁ * b₂ by ring]; exact mul_mem (hb₁ g' hg') hb₂A
  obtain ⟨b, hbA, hbM, htb⟩ := key t htR
  obtain ⟨b', hb', rfl⟩ := Subalgebra.mem_map.1 hbA
  have hb0 : ((b' : K) : Ω) ≠ 0 := hbM.ne_zero
  let sD : Finset K := (t.image (· * ((b' : K) : Ω))).subtype (· ∈ K)
  have hsD : ∀ a ∈ sD, a ∈ A' := by
    intro a ha
    rw [Finset.mem_subtype] at ha
    obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 ha
    have : ((a : K) : Ω) ∈ A := hga ▸ htb g hg
    exact coe_mem_map_val_iff.1 this
  set B : Subalgebra k K := A' ⊔ Algebra.adjoin k ((fun a => a / b') '' (sD : Set K)) with hB
  have hBmap : B.map K.val ≤ C.R := by
    refine Subalgebra.map_le.2 (sup_le (fun f hf => hDO.1 (coe_mem_map_val_iff.2 hf)) (Algebra.adjoin_le ?_))
    rintro _ ⟨a, ha, rfl⟩
    change (((a / b' : K)) : Ω) ∈ C.R
    rw [Finset.mem_coe, Finset.mem_subtype] at ha
    obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 ha
    rw [IntermediateField.coe_div, ← hga, mul_div_cancel_right₀ _ hb0]
    exact htR g hg
  have hB₀le : B₀ ≤ B.map K.val := by
    rw [← ht]
    refine Algebra.adjoin_le fun g hg => ?_
    have hgK : g ∈ K := C.mem_field_of_mem_localRing (htR g hg)
    have hgbK : g * ((b' : K) : Ω) ∈ K := K.mul_mem hgK b'.2
    have ha : (⟨g * ((b' : K) : Ω), hgbK⟩ : K) ∈ sD :=
      Finset.mem_subtype.2 (Finset.mem_image_of_mem _ hg)
    have : (((⟨g * ((b' : K) : Ω), hgbK⟩ : K) / b' : K) : Ω) = g := by
      rw [IntermediateField.coe_div]
      exact mul_div_cancel_right₀ _ hb0
    rw [← this]
    exact coe_mem_map_val_iff.2 ((le_sup_right : Algebra.adjoin k _ ≤ B) (Algebra.subset_adjoin ⟨_, ha, rfl⟩))
  have hctrB : localizationAtCenterSubalgebra w (B.map K.val) = C.R := by
    apply le_antisymm
    · rw [hRB₀]; exact localizationAtCenterSubalgebra_le_of_le (hBmap.trans hRB₀.le)
    · rw [hRB₀]; exact localizationAtCenterSubalgebra_mono hB₀le
  refine ⟨R', x, ⟨⟨C.c, y, hRM⟩, hxI, W, hWI⟩, hAR,
    ⟨sD, b', hsD, hb', hmonoR b' hbM, fun f hf => C.valuation_le_one (hBmap (coe_mem_map_val_iff.2 hf)), fun f => ?_⟩,
    fun ψ hψ => ?_⟩
  · rw [exists_div_iff_mem_localizationAtCenterSubalgebra, hctrB]; exact Iff.rfl
  · have hS := hSees (ψ : Ω) (Finset.mem_map_of_mem _ hψ)
    exact ⟨hmonoR ψ hS.1, fun h1 => hS.2.1 h1⟩

end Desingularization.SemistableReduction.Charts
