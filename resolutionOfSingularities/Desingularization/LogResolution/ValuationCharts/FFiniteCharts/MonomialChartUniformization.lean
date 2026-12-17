import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalMonomialization
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials

set_option maxHeartbeats 800000 in
theorem monomialChartUniformization_of_hasLocalMonomialization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hC : ChartIsRegularLocal k Ω w)
    (κ : Subfield Ω) (K : IntermediateField k Ω) (L : IntermediateField κ Ω) (hLK : (L : Set Ω) = K) (hG : IsFinGenOverGround κ w K) (hE : HasLocalMonomialization κ w K) : Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L) := by
  classical
  intro A' hfg hfr hle Ψ' h0
  have hm : ∀ f, f ∈ L ↔ f ∈ K := fun f => Set.ext_iff.1 hLK f
  obtain ⟨A₀, hA₀⟩ := hG
  have := essFiniteType_of_isAffineModel hk hLK hA₀
  set A : Subalgebra k Ω := ofGroundSubalgebra hk (A'.map L.val) with hA
  have hAaff : IsAffineModel κ w K A := by
    refine isAffineModel_ofGroundSubalgebra hk hA₀ (hfg.map _) (fun f hf => ?_) fun f => ⟨fun hf => ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
      exact hle g hg
    · obtain ⟨g, h, -, e⟩ := IsFractionRing.div_surjective (A := A') (⟨f, (hm f).2 hf⟩ : L)
      refine ⟨((g : A') : L), coe_mem_map_val_iff.2 g.2, ((h : A') : L), coe_mem_map_val_iff.2 h.2, ?_⟩
      have := congrArg Subtype.val e
      simp only [IntermediateField.coe_div] at this
      rw [← this]; rfl
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact (hm _).1 (L.div_mem (map_val_le_toSubalgebra _ hg) (map_val_le_toSubalgebra _ hh))
  let Ψ : Finset Ω := Ψ'.map (Function.Embedding.subtype _)
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    obtain ⟨ψ', hψ', rfl⟩ := Finset.mem_map.1 hψ
    refine ⟨(hm _).1 ψ'.2, fun h => h0 ?_⟩
    have : ψ' = 0 := Subtype.ext h
    rwa [this] at hψ'
  obtain ⟨C, hCG, hDO, hSees⟩ := hE A hAaff Ψ hΨ
  obtain ⟨hRLR, hdimC, hmaxC⟩ := hC K C
  have hκR : ∀ c ∈ κ, c ∈ C.R := fun c hc => hDO.1 (hAaff.ground_subset c hc)
  have hmL : ∀ {f}, f ∈ C.R → f ∈ L := fun hf => (hm _).2 (C.mem_of_mem_centerRing hf)
  have hRK : toGroundSubalgebra C.R hκR ≤ L.toSubalgebra := fun f hf => hmL hf
  set R' : Subalgebra κ L := (toGroundSubalgebra C.R hκR).comap L.val with hR'
  have hmapR : R'.map L.val = toGroundSubalgebra C.R hκR := map_comap_val_of_le hRK
  obtain ⟨B₀, hB₀, hRB₀⟩ := (isCenterOfFiniteType_iff C κ).1 hCG
  let e : R' ≃ₐ[κ] toGroundSubalgebra C.R hκR :=
    (Subalgebra.equivMapOfInjective R' L.val val_injective).trans (Subalgebra.equivOfEq _ _ hmapR)
  have hr := C.r_eq.trans (rationalRank_restrict_eq_of_coe_eq hLK).symm
  let x : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → R' := fun i =>
    ⟨⟨C.x (Fin.cast hr.symm i), hmL (C.x_mem _).1⟩, (C.x_mem _).1⟩
  let y : Fin C.c → R' := fun j => ⟨⟨C.y j, hmL (C.y_mem j).1⟩, (C.y_mem j).1⟩
  have hmonoR : ∀ ψ : L, C.IsMonomial (ψ : Ω) → Desingularization.IsUnitTimesMonomial R' x ψ := by
    rintro ψ ⟨u, hu, hu1, a, hψ⟩
    refine isUnitTimesMonomial_of_eq_mul_prod_zpow x (by rw [hmapR]; exact hu) hu1 (by rw [hmapR]; exact C.inv_mem hu hu1)
      (fun i => a (Fin.cast hr.symm i)) ψ ?_
    rw [hψ]
    congr 1
    exact (prod_comp_finCast hr (fun j => C.x j ^ a j)).symm
  have hreg : IsRegularLocalRing R' := IsRegularLocalRing.of_ringEquiv (R := C.R) e.toRingEquiv.symm
  have hEss : Algebra.EssFiniteType κ R' := by
    refine (Algebra.EssFiniteType.iff_of_algEquiv e).2 ?_
    rw [show toGroundSubalgebra C.R hκR = centerSubalgebra w (toGroundSubalgebra B₀ hB₀.ground_subset) from SetLike.ext fun f => by rw [mem_toGroundSubalgebra, hRB₀]; rfl]
    exact essFiniteType_centerSubalgebra_of_fg (toGroundSubalgebra_fg hk hB₀)
  have hfrR : IsFractionRing R' L := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, h0, hf⟩ := C.exists_eq_div ((hm _).1 f.2)
    exact ⟨⟨g, hmL hg⟩, hg, ⟨h, hmL hh⟩, hh, fun e => h0 (congrArg Subtype.val e),
      Subtype.ext (by simp [hf])⟩
  have hmaxR : ∀ f : R', f ∈ IsLocalRing.maximalIdeal R' ↔ Desingularization.restrict w L f < 1 := by
    intro f
    let e' : R' ≃+* C.R := e.toRingEquiv
    have h1 := hmaxC (e' f)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] at h1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h1
  have hspanR : Ideal.span (Set.range (Fin.append x y)) = IsLocalRing.maximalIdeal R' := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmaxR _).2 ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact (C.x_mem _).2
      · simp only [Fin.append_right]; exact (C.y_mem _).2
    · intro f hf
      obtain ⟨a, b, ha, hb, hfab⟩ := C.max_eq ((f : L) : Ω) f.2 ((hmaxR f).1 hf)
      refine (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨Fin.append (fun i => ⟨⟨a (Fin.cast hr.symm i), hmL (ha _)⟩, ha _⟩)
          (fun j => ⟨⟨b j, hmL (hb j)⟩, hb j⟩), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, smul_eq_mul]
      push_cast
      rw [hfab, sum_comp_finCast hr (fun i => a i * C.x i)]
  have hdimR : ringKrullDim R' = ((Desingularization.rationalRank (Desingularization.restrict w L) + C.c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ← hr]; exact hdimC
  have hRM : Desingularization.IsRegularLocalModel (Desingularization.restrict w L) R' (Fin.append x y) :=
    ⟨hreg, hEss, hfrR, fun f => C.valuation_le_one f.2, hmaxR, hspanR, hdimR⟩
  have hxI : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) (fun i => (x i : L)) :=
    (multiplicativelyIndependentValues_restrict_iff _).2 (prop_comp_finCast hr (fun n x => Desingularization.MultiplicativelyIndependentValues w x) C.x C.valIndep)
  obtain ⟨W₀, hW₀, hWI⟩ := ResidueIndependence.exists_algebraicIndependentResidues_of_integral (w := Desingularization.restrict w L) (restrict_algebraMap_eq_one_of_isAffineModel hA₀) (R := R') (fun f hf => C.valuation_le_one hf)
    (fun f hf h1 => C.inv_mem hf h1) fun f h1 => by
      obtain ⟨G, hG, hc, hv⟩ := C.res_int f ((hm _).1 f.2) h1
      obtain ⟨G', hG', -, hmon⟩ := lifts_and_degree_eq_and_monic (f := L.val.toRingHom)
        ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hmL (hc n)⟩, rfl⟩) hG
      refine ⟨G', hmon, fun i => ?_, ?_⟩
      · have := hc i
        rw [← hG', coeff_map] at this; exact this
      · rw [← hG', eval_map] at hv
        have e2 := hom_eval₂ G' (RingHom.id L) L.val.toRingHom f
        exact lt_of_eq_of_lt (congrArg w e2) hv
  let W : Fin (Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → R' := fun l => ⟨W₀ l, hW₀ l⟩
  have hAR : A' ≤ R' := fun f hf => hDO.1 (coe_mem_map_val_iff.2 hf)
  obtain ⟨t, ht⟩ := hB₀.exists_finset_eq_adjoin_union
  have htR : ∀ g ∈ t, g ∈ C.R := fun g hg => by
    rw [hRB₀]; exact le_centerSubalgebra B₀ (ht ▸ Algebra.subset_adjoin (Or.inr hg))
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
  have hb0 : ((b' : L) : Ω) ≠ 0 := hbM.ne_zero
  let sD : Finset L := (t.image (· * ((b' : L) : Ω))).subtype (· ∈ L)
  have hsD : ∀ a ∈ sD, a ∈ A' := by
    intro a ha
    rw [Finset.mem_subtype] at ha
    obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 ha
    have : ((a : L) : Ω) ∈ A := hga ▸ htb g hg
    exact coe_mem_map_val_iff.1 this
  set B : Subalgebra κ L := A' ⊔ Algebra.adjoin κ ((fun a => a / b') '' (sD : Set L)) with hB
  have hBmap : B.map L.val ≤ toGroundSubalgebra C.R hκR := by
    refine Subalgebra.map_le.2 (sup_le (fun f hf => hDO.1 (coe_mem_map_val_iff.2 hf)) (Algebra.adjoin_le ?_))
    rintro _ ⟨a, ha, rfl⟩
    change (((a / b' : L)) : Ω) ∈ C.R
    rw [Finset.mem_coe, Finset.mem_subtype] at ha
    obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 ha
    rw [IntermediateField.coe_div, ← hga, mul_div_cancel_right₀ _ hb0]
    exact htR g hg
  have hB₀le : B₀ ≤ ofGroundSubalgebra hk (B.map L.val) := by
    rw [ht]
    refine Algebra.adjoin_le fun g hg => ?_
    rcases hg with hg | hg
    · exact (B.map L.val).algebraMap_mem ⟨g, hg⟩
    have hgK : g ∈ L := hmL (htR g hg)
    have hgbK : g * ((b' : L) : Ω) ∈ L := L.mul_mem hgK b'.2
    have ha : (⟨g * ((b' : L) : Ω), hgbK⟩ : L) ∈ sD :=
      Finset.mem_subtype.2 (Finset.mem_image_of_mem _ hg)
    have : (((⟨g * ((b' : L) : Ω), hgbK⟩ : L) / b' : L) : Ω) = g := by
      rw [IntermediateField.coe_div]
      exact mul_div_cancel_right₀ _ hb0
    rw [← this]
    exact coe_mem_map_val_iff.2 ((le_sup_right : Algebra.adjoin κ _ ≤ B) (Algebra.subset_adjoin ⟨_, ha, rfl⟩))
  have hctrB : centerSubalgebra w (ofGroundSubalgebra hk (B.map L.val)) = C.R := by
    apply le_antisymm
    · rw [hRB₀]; exact centerSubalgebra_le_of_le_centerSubalgebra fun f hf => hRB₀.le (hBmap hf)
    · rw [hRB₀]; exact centerSubalgebra_mono hB₀le
  refine ⟨R', x, ⟨⟨C.c, y, hRM⟩, hxI, W, hWI⟩, hAR,
    ⟨sD, b', hsD, hb', hmonoR b' hbM, fun f hf => C.valuation_le_one (hBmap (coe_mem_map_val_iff.2 hf)), fun f => ?_⟩,
    fun ψ hψ => ?_⟩
  · rw [exists_div_iff_mem_centerSubalgebra]; exact (SetLike.ext_iff.1 hctrB (f : Ω)).symm
  · have hS := hSees (ψ : Ω) (Finset.mem_map_of_mem _ hψ)
    exact ⟨hmonoR ψ hS.1, fun h1 => hS.2.1 h1⟩

theorem localUniformizationOverGroundIff_of_chartIsRegularLocal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hDG : ChartGroundedOfDenOverOrLE k Ω w) (hC : ChartIsRegularLocal k Ω w) : LocalUniformizationOverGroundIff k Ω w :=
  fun κ K L h hG => ⟨hasLocalMonomialization_of_monomialChartUniformization p hk hDG κ K L h, monomialChartUniformization_of_hasLocalMonomialization p hk hC κ K L h hG⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
