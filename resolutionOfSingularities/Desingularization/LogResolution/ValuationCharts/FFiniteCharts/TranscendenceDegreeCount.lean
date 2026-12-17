import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PDegreeOverGround
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

theorem le_of_algebraicIndependent_of_isIntegral {κ M : Type u} [Field κ] [Field M] [Algebra κ M] (F : IntermediateField κ M) {d m : ℕ}
    (hd : Algebra.trdeg κ F = d) (x : Fin m → M) (hx : AlgebraicIndependent κ x) (hi : ∀ i, IsIntegral F (x i)) :
    m ≤ d := by
  let E := algebraicClosure F M
  have hE : ∀ i, x i ∈ E := fun i => mem_algebraicClosure_iff'.2 (hi i)
  have hI' : AlgebraicIndependent κ fun i => (⟨_, hE i⟩ : E) :=
    AlgebraicIndependent.of_comp (E.val.restrictScalars κ) hx
  have h2 := hI'.lift_cardinalMk_le_trdeg
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  have : FaithfulSMul κ F := (faithfulSMul_iff_algebraMap_injective κ F).2 (algebraMap κ F).injective
  rw [← trdeg_add_eq κ F, hd, trdeg_eq_zero (R := F) (A := E)] at h2
  simpa using h2

theorem exists_algebraicIndependent_of_trdeg_eq {κ F : Type u} [Field κ] [Field F] [Algebra κ F] {d : ℕ} (hd : Algebra.trdeg κ F = d) :
    ∃ x : Fin d → F, AlgebraicIndependent κ x := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' κ F
  have hc : Cardinal.mk ι = d := by rw [← hd]; exact hx.cardinalMk_eq_trdeg
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin d) := Cardinal.mk_eq_nat_iff.1 hc
  exact ⟨_, hx.1.comp ε.symm ε.symm.injective⟩

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem numResidueCoords_eq_add_residueTrdeg (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω) (hL : ∀ f, f ∈ L ↔ f ∈ K) {e : ℕ}
    (he : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) κ e) :
    C.s = e + Desingularization.residueTrdeg κ (Desingularization.restrict w L) := by
  classical
  obtain ⟨B, hB, hR0⟩ := hC
  have hR : C.R = centerSubalgebra w B := SetLike.coe_injective (hR0.trans (coe_centerSubalgebra (w := w) B).symm)
  have hBR : B ≤ C.R := hR ▸ le_centerSubalgebra B
  have h1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have hi : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := fun f hf h => C.inv_mem hf h
  have hκ : ∀ c : κ, (c : Ω) ∈ C.R := fun c => hBR (hB.ground_subset c c.2)
  let V := w.valuationSubring
  let kV := IsLocalRing.ResidueField V
  let j : κ →+* V := κ.subtype.codRestrict _ fun c => h1 _ (hκ c)
  letI : Algebra κ V := j.toAlgebra
  letI : Algebra κ kV := ((valuationResidue w).comp j).toAlgebra
  haveI : CharP kV (ringExpChar Ω) :=
    charP_of_injective_algebraMap (algebraMap κ kV).injective (ringExpChar Ω)
  let F : IntermediateField κ kV := (residueSubfield h1 hi).toIntermediateField fun c => ⟨c, hκ c, rfl⟩
  haveI : CharP F (ringExpChar Ω) := (RingHom.charP_iff_charP F.val.toRingHom (ringExpChar Ω)).2 inferInstance
  have hev : ∀ {m : ℕ} (W : Fin m → V) (P : MvPolynomial (Fin m) κ),
      MvPolynomial.aeval (fun i => valuationResidue w (W i)) P = valuationResidue w (MvPolynomial.aeval W P) ∧
      ((MvPolynomial.aeval W P : V) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P := fun W P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C]; exact ⟨rfl, rfl⟩
    | add P Q hP hQ => simp only [map_add, hP.1, hQ.1, ← hP.2, ← hQ.2]; exact ⟨trivial, rfl⟩
    | mul_X P i hP => simp only [map_mul, MvPolynomial.aeval_X, hP.1, ← hP.2]; exact ⟨trivial, rfl⟩
  have hind : ∀ {m : ℕ} (W : Fin m → V), Desingularization.AlgebraicIndependentResidues κ w (fun i => (W i : Ω)) ↔
      AlgebraicIndependent κ fun i => valuationResidue w (W i) := fun W => by
    rw [algebraicIndependent_iff]
    refine ⟨fun h P hP => by_contra fun h0 => ?_, fun h P hP => ?_⟩
    · rw [(hev W P).1, valuationResidue_eq_zero_iff, (hev W P).2, h P h0] at hP; exact lt_irrefl _ hP
    · rw [← (hev W P).2]
      refine le_antisymm (MvPolynomial.aeval W P).2 (not_lt.1 fun hlt => hP (h P ?_))
      rw [(hev W P).1, valuationResidue_eq_zero_iff]; exact hlt
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin_union
  have hSSubB : ∀ z ∈ S, z ∈ B := fun z hz => hS ▸ Algebra.subset_adjoin (Or.inr hz)
  let T : Finset kV := S.attach.image fun z => valuationResidue w ⟨z.1, h1 _ (hBR (hSSubB _ z.2))⟩
  have hFT : IntermediateField.adjoin κ (T : Set kV) = F := by
    refine le_antisymm (adjoin_le_iff.2 fun z hz => ?_) ?_
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨_, hBR (hSSubB _ z.2), rfl⟩
    set E := IntermediateField.adjoin κ (T : Set kV)
    let D : Subalgebra k Ω :=
      { carrier := {f | ∃ hf : w f ≤ 1, valuationResidue w ⟨f, hf⟩ ∈ E}
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          have := E.mul_mem ha' hb'
          rw [← map_mul] at this
          exact ⟨_, this⟩
        add_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          have := E.add_mem ha' hb'
          rw [← map_add] at this
          exact ⟨_, this⟩
        algebraMap_mem' := fun c => ⟨_, E.algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩⟩ }
    have hBD : B ≤ D := hS.le.trans (Algebra.adjoin_le (by
      rintro z (hz | hz)
      · exact ⟨_, E.algebraMap_mem ⟨z, hz⟩⟩
      · exact ⟨_, subset_adjoin κ _ (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩))⟩))
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, h, hh, hh1, e⟩ := mem_centerSubalgebra.1 (hR ▸ hf)
    obtain ⟨hg1, hg2⟩ := hBD hg
    obtain ⟨hh2, hh3⟩ := hBD hh
    have h0 : h ≠ 0 := by rintro rfl; simp at hh1
    have hr0 : valuationResidue w ⟨h, hh2⟩ ≠ 0 := fun hz => by rw [valuationResidue_eq_zero_iff] at hz; exact hz.ne hh1
    have : valuationResidue w ⟨f, h1 f hf⟩ = valuationResidue w ⟨g, hg1⟩ / valuationResidue w ⟨h, hh2⟩ := by
      rw [eq_div_iff hr0, ← map_mul]
      congr 1
      exact Subtype.ext (by show f * h = g; rw [e, div_mul_cancel₀ _ h0])
    rw [this]; exact E.div_mem hg2 hh3
  haveI : Algebra.EssFiniteType κ F := IntermediateField.essFiniteType_iff.2 ⟨T, hFT⟩
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat F
  let ρ : C.R →+* F := ((valuationResidue w).comp (C.R.val.toRingHom.codRestrict V fun f => h1 f f.2)).codRestrict _
    fun f => ⟨f, f.2, rfl⟩
  have hρs : Function.Surjective ρ := by rintro ⟨_, f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
  have hρ0 : ∀ f : C.R, ρ f = 0 ↔ w (f : Ω) < 1 := fun f => by
    rw [← valuationResidue_eq_zero_iff (w := w) ⟨(f : Ω), h1 f f.2⟩]; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let W : Fin C.s → C.R := fun l => ⟨C.W l, C.W_mem l⟩
  have hsum : ∀ g : (Fin C.s → Fin (ringExpChar Ω)) → C.R,
      ρ (∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω)) =
        ∑ I, pMonomial (ringExpChar Ω) (ρ ∘ W) I * ρ (g I) ^ (ringExpChar Ω) :=
    fun g => by simp [pMonomial]
  have hco : ∀ g : (Fin C.s → Fin (ringExpChar Ω)) → C.R,
      ((∑ I, pMonomial (ringExpChar Ω) W I * g I ^ (ringExpChar Ω) : C.R) : Ω) =
        ∑ I, (∏ l, C.W l ^ (I l : ℕ)) * (g I : Ω) ^ (ringExpChar Ω) := fun g => by simp [pMonomial, W]
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar Ω) (ρ ∘ W) := by
    refine isPBasis_of_forall_eq_sum_of_isPIndependent (ringExpChar Ω) (fun z => ?_) fun a ha I => ?_
    · obtain ⟨f, rfl⟩ := hρs z
      obtain ⟨g, hg, h⟩ := C.res_pb f f.2
      refine ⟨fun I => ρ ⟨g I, hg I⟩, ?_⟩
      rw [← hsum fun I => ⟨g I, hg I⟩, ← sub_eq_zero, ← map_sub, hρ0, AddSubgroupClass.coe_sub, hco]
      exact h
    · choose g hg using fun I => hρs (a I)
      rw [← hg I, hρ0]
      refine C.res_pind (fun I => g I) (fun I => (g I).2) ?_ I
      rw [← hco, ← hρ0, hsum]
      simpa only [hg] using ha
  have hs : C.s = e + d :=
    hasPDegree_unique (Ω := Ω) ⟨_, hpb⟩ (Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg (ringExpChar Ω) κ F e d he hd)
  rw [hs]
  congr 1
  have hb : ∀ m ∈ {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W}, m ≤ d := by
    rintro m ⟨U, hU⟩
    have hU' := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff U).1 hU
    have hU1 : ∀ i, w (U i : Ω) ≤ 1 := fun i => by
      have := hU' (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
      rw [MvPolynomial.aeval_X] at this; exact this.le
    have hI := (hind fun i => ⟨U i, hU1 i⟩).1 hU'
    exact le_of_algebraicIndependent_of_isIntegral F hd _ hI fun i => (isResidueIntegral_iff_isIntegral_valuationResidue h1 hi _ (hU1 i)).1 ⟨hU1 i, C.res_int _ ((hL _).1 (U i).2) (hU1 i)⟩
  have hm : d ∈ {m | ∃ W : Fin m → L, Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w L) W} := by
    obtain ⟨x, hx⟩ := exists_algebraicIndependent_of_trdeg_eq hd
    choose g hg using fun i => hρs (x i)
    refine ⟨fun i => ⟨g i, (hL _).2 (C.mem_of_mem_centerRing (g i).2)⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.algebraicIndependentResidues_restrict_iff _).2 ?_⟩
    refine (hind fun i => ⟨g i, h1 _ (g i).2⟩).2 ?_
    have := hx.map' (f := F.val) F.val.injective
    convert this using 1
    funext i
    exact congrArg Subtype.val (hg i)
  exact le_antisymm (le_csSup ⟨d, hb⟩ hm) (csSup_le ⟨d, hm⟩ hb)

theorem trdeg_eq_add_residueTrdeg_and_rationalRank_eq (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω) (hL : ∀ f, f ∈ L ↔ f ∈ K) :
    Algebra.trdeg κ L = (C.r + C.c + Desingularization.residueTrdeg κ (Desingularization.restrict w L) : ℕ) ∧ Desingularization.rationalRank (Desingularization.restrict w L) = C.r := by
  obtain ⟨B, hB, -⟩ := id hC
  obtain rfl : L = overGround κ K (fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)) := SetLike.ext hL
  obtain ⟨e, he⟩ := exists_hasPDegree_of_isAffineModel hB
  obtain ⟨n, hn, hK⟩ := hasPDegree_add_trdeg_overGround hk hB he
  haveI : CharP K (ringExpChar Ω) :=
    (RingHom.charP_iff_charP K.val.toRingHom (ringExpChar Ω)).2 inferInstance
  obtain ⟨t, ht, -⟩ := exists_isPBasis_coords C
  have h1 := hasPDegree_unique (Ω := Ω) ⟨t, ht⟩ hK
  have h2 := numResidueCoords_eq_add_residueTrdeg hk C hC _ hL he
  refine ⟨?_, C.r_eq.symm⟩
  rw [hn]
  simp only [ValuationChart.CoordinateIndex, Fintype.card_sum, Fintype.card_fin] at h1
  congr 1; omega

theorem numParamCoords_eq_corank (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (C : ValuationChart w K) (hC : C.IsCenterOfFiniteType κ) (L : IntermediateField κ Ω) (hL : ∀ f, f ∈ L ↔ f ∈ K) : C.c = corank w L := by
  obtain ⟨h1, h2⟩ := trdeg_eq_add_residueTrdeg_and_rationalRank_eq hk C hC L hL
  rw [corank, h1, h2, Cardinal.toNat_natCast]; omega

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
