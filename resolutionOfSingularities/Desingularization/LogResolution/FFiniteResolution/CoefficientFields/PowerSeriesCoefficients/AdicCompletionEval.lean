import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueCoordPBasis

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

private theorem trdeg_finite_of_essFiniteType {k K : Type u} [Field k] [Field K] [Algebra k K]
    (hK : Algebra.EssFiniteType k K) : Algebra.trdeg k K < Cardinal.aleph0 := by
  have : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  have := Algebra.IsAlgebraic.trdeg_le_cardinalMk (R := k) (A := K)
    (s := (Algebra.EssFiniteType.finset k K : Set K))
  exact lt_of_le_of_lt (by simpa using this) Cardinal.natCast_lt_aleph0

theorem exists_isPBasis_residue (p : ℕ) [Fact p.Prime] {k R : Type u} [Field k] [CharP k p] [CommRing R] [IsLocalRing R]
    [Algebra k R] [Algebra.EssFiniteType k R] (hk : IsFrobeniusFinite p k) :
    ∃ (s : ℕ) (W : Fin s → R), IsPBasis p (IsLocalRing.residue R ∘ W) := by
  have : CharP (IsLocalRing.ResidueField R) p :=
    charP_of_injective_algebraMap (algebraMap k (IsLocalRing.ResidueField R)).injective p
  have hE : Algebra.EssFiniteType k (IsLocalRing.ResidueField R) :=
    inferInstanceAs (Algebra.EssFiniteType k (R ⧸ IsLocalRing.maximalIdeal R))
  obtain ⟨⟨e, he⟩, -⟩ := PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p k hk
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_finite_of_essFiniteType hE)
  obtain ⟨t, ht⟩ := PBasisProperties.pDegreeAddTrdeg p k (IsLocalRing.ResidueField R) e d he hd
  choose W hW using fun i => IsLocalRing.residue_surjective (R := R) (t i)
  refine ⟨e + d, W, ?_⟩
  have : (IsLocalRing.residue R ∘ W) = t := funext hW
  rw [this]; exact ht

theorem apply_sum_prod_mul_pow_eq_one_of_isPBasis (p : ℕ) [hp : Fact p.Prime] {R : Type u} [CommRing R] [IsLocalRing R] (v : R → ℝ≥0) (hle : ∀ x, v x ≤ 1)
    (hmax : ∀ x, x ∈ IsLocalRing.maximalIdeal R ↔ v x < 1) {s : ℕ} (W : Fin s → R)
    (hW : IsPBasis p (IsLocalRing.residue R ∘ W)) (a : (Fin s → Fin p) → R) (ha : ∃ I, v (a I) = 1) :
    v (∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p) = 1 := by
  by_contra hne
  have hlt : v (∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p) < 1 := lt_of_le_of_ne (hle _) hne
  have h0 : IsLocalRing.residue R (∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((hmax _).2 hlt)
  simp only [map_sum, map_mul, map_prod, map_pow] at h0
  obtain ⟨c, -, hc⟩ := hW 0
  have e1 : (fun I => IsLocalRing.residue R (a I)) = c := hc _ (by
    rw [← h0]; rfl)
  have e2 : (fun _ => (0 : IsLocalRing.ResidueField R)) = c := hc _ (by
    simp [zero_pow hp.out.ne_zero])
  obtain ⟨I, hI⟩ := ha
  have : IsLocalRing.residue R (a I) = 0 := by
    have := congrFun (e1.trans e2.symm) I; simpa using this
  have := (hmax _).1 ((IsLocalRing.residue_eq_zero_iff _).1 this)
  rw [hI] at this; exact lt_irrefl _ this

theorem exists_apply_sub_sum_prod_mul_pow_lt_one (p : ℕ) {R : Type u} [CommRing R] [IsLocalRing R] (v : R → ℝ≥0)
    (hmax : ∀ x, x ∈ IsLocalRing.maximalIdeal R ↔ v x < 1) {s : ℕ} (W : Fin s → R)
    (hW : IsPBasis p (IsLocalRing.residue R ∘ W)) (f : R) :
    ∃ a : (Fin s → Fin p) → R, v (f - ∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p) < 1 := by
  obtain ⟨b, hb, -⟩ := hW (IsLocalRing.residue R f)
  choose a ha using fun I => IsLocalRing.residue_surjective (R := R) (b I)
  refine ⟨a, (hmax _).1 ((IsLocalRing.residue_eq_zero_iff _).1 ?_)⟩
  simp only [map_sub, map_sum, map_mul, map_prod, map_pow, ha]
  rw [sub_eq_zero, hb]; rfl

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueCoordPBasis

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable (p : ℕ) [Fact p.Prime]

theorem existsChartOverAlgebraWithMonomials : ExistsChartOverAlgebraWithMonomials.{u} p := by
  intro Ω _ _ w κ l hκ hvff hth hE A Ψ hAfg hAl hfr hΨ
  classical
  let Al : Subalgebra κ l := A.comap l.val
  have hmemAl : ∀ y : l, y ∈ Al ↔ (y : Ω) ∈ A := fun y => Iff.rfl
  have hAlfg : Al.FG := by
    obtain ⟨G, hG⟩ := hAfg
    have hGl : ∀ g ∈ G, g ∈ l := fun g hg => (hAl g (hG ▸ Algebra.subset_adjoin hg)).1
    refine ⟨G.subtype (· ∈ l), ?_⟩
    apply Subalgebra.map_injective (f := l.val) Subtype.val_injective
    rw [AlgHom.map_adjoin]
    have h1 : (l.val '' ((G.subtype (· ∈ l) : Finset l) : Set l)) = (G : Set Ω) := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact (Finset.mem_subtype.1 hy)
      · intro hz; exact ⟨⟨z, hGl z hz⟩, Finset.mem_subtype.2 hz, rfl⟩
    rw [h1, hG]
    ext z; constructor
    · intro hz; exact ⟨⟨z, (hAl z hz).1⟩, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact hy
  have hfrac : IsFractionRing Al l := by
    have : FaithfulSMul Al l := (faithfulSMul_iff_algebraMap_injective Al l).2 (by
      intro a b h; exact Subtype.ext h)
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a, ha, b, hb, hab⟩ := hfr (z : Ω) z.2
    refine ⟨⟨⟨a, (hAl a ha).1⟩, ha⟩, ⟨⟨b, (hAl b hb).1⟩, hb⟩, ?_⟩
    apply Subtype.ext
    simpa using hab
  have hle : ∀ f ∈ Al, Desingularization.restrict w l f ≤ 1 := fun f hf => (hAl _ hf).2
  let Ψl : Finset l := Ψ.subtype (· ∈ l)
  have h0 : (0 : l) ∉ Ψl := by
    intro h; exact (hΨ _ (Finset.mem_subtype.1 h)).2 rfl
  obtain ⟨R, x, hch, hAR, hden, hmono⟩ := hE Al hAlfg hfrac hle Ψl h0
  obtain ⟨⟨c, y, hreg⟩, -, -⟩ := id hch
  obtain ⟨s, b, hs, hb, hbm, hBle, hloc⟩ := hden
  obtain ⟨hRL, hEssFiniteType, -, hle1, hmax, -, -⟩ := id hreg
  have := hRL
  have := hEssFiniteType
  obtain ⟨s', W, hW⟩ := ResidueCoordPBasis.exists_isPBasis_residue p (k := κ) (R := R) hκ
  let vR : R → ℝ≥0 := fun z => Desingularization.restrict w l (z : l)
  have hcoe : ∀ (a : (Fin s' → Fin p) → R),
      ((∑ I, (∏ k, W k ^ (I k : ℕ)) * a I ^ p : R) : l) =
        ∑ I, (∏ k, ((W k : R) : l) ^ (I k : ℕ)) * ((a I : R) : l) ^ p := by
    intro a; push_cast; rfl
  let C : CoordinateChart p w κ l :=
    { B := Al ⊔ Algebra.adjoin κ ((fun a => a / b) '' (s : Set l))
      S := R, x := x, c := c, y := y, s := s', W := W
      fg := by
        rw [← Finset.coe_image]; exact hAlfg.sup (Subalgebra.fg_adjoin_finset _)
      loc := hloc
      chart := hch
      regm := hreg
      resInd := fun a ha => by
        rw [← hcoe]; exact ResidueCoordPBasis.apply_sum_prod_mul_pow_eq_one_of_isPBasis p vR hle1 hmax W hW a ha
      resSpan := fun f => by
        obtain ⟨a, ha⟩ := ResidueCoordPBasis.exists_apply_sub_sum_prod_mul_pow_lt_one p vR hmax W hW f
        exact ⟨a, by rw [← hcoe]; exact ha⟩ }
  refine ⟨C, ?_, ?_, ?_⟩
  · let P : Subring Ω := Subring.closure ((A : Set Ω) ∪ (fun a => a / (b : Ω)) ''
      ((s.image (fun a : l => (a : Ω)) : Finset Ω) : Set Ω))
    let Pκ : Subalgebra κ Ω :=
      { P.toSubsemiring with algebraMap_mem' := fun r => Subring.subset_closure (Or.inl (A.algebraMap_mem r)) }
    have hAlQ : Al ≤ Pκ.comap l.val := fun y hy => Subring.subset_closure (Or.inl hy)
    have hTQ : Algebra.adjoin κ ((fun a => a / b) '' (s : Set l)) ≤ Pκ.comap l.val := by
      rw [Algebra.adjoin_le_iff]
      rintro z ⟨a, ha, rfl⟩
      refine Subring.subset_closure (Or.inr ⟨(a : Ω), Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha), ?_⟩)
      simp
    refine ⟨s.image (fun a : l => (a : Ω)), (b : Ω), ?_, Subring.subset_closure (hb : (b : Ω) ∈ A),
      ⟨b, rfl, hbm⟩, ?_⟩
    · intro a ha
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
      exact Subring.subset_closure (hs a' ha' : ((a' : l) : Ω) ∈ A)
    · rintro z ⟨y, hy, rfl⟩
      exact (sup_le hAlQ hTQ) hy
  · intro a ha
    exact ⟨⟨a, (hAl a ha).1⟩, hAR (show (⟨a, (hAl a ha).1⟩ : l) ∈ Al from ha), rfl⟩
  · intro g hg
    exact ⟨⟨g, (hΨ g hg).1⟩, rfl, (hmono _ (show (⟨g, (hΨ g hg).1⟩ : l) ∈ Ψ.subtype (· ∈ l) from Finset.mem_subtype.2 hg)).1⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueCoordPBasis

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem isPBasis_residue_residueCoord {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) [IsLocalRing C.S]
    [CharP C.S p] (hle : ∀ x : C.S, Desingularization.restrict w l (x : l) ≤ 1)
    (hmax : ∀ x : C.S, x ∈ IsLocalRing.maximalIdeal C.S ↔ Desingularization.restrict w l (x : l) < 1) :
    IsPBasis p (IsLocalRing.residue C.S ∘ C.W) := by
  intro f
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective f
  obtain ⟨a, ha⟩ := C.resSpan f
  have hcoe : ∀ (a : (Fin C.s → Fin p) → C.S),
      ((∑ I, (∏ k, C.W k ^ (I k : ℕ)) * a I ^ p : C.S) : l) =
        ∑ I, (∏ k, ((C.W k : C.S) : l) ^ (I k : ℕ)) * ((a I : C.S) : l) ^ p := by
    intro a; push_cast; rfl
  refine ⟨fun I => IsLocalRing.residue C.S (a I), ?_, ?_⟩
  · have h1 : f - ∑ I, (∏ k, C.W k ^ (I k : ℕ)) * a I ^ p ∈ IsLocalRing.maximalIdeal C.S := by
      rw [hmax]; push_cast; exact ha
    have h2 := (IsLocalRing.residue_eq_zero_iff _).2 h1
    simp only [RingHom.map_sub, (IsLocalRing.residue C.S).map_finsetSum, map_mul, map_prod, map_pow, sub_eq_zero] at h2
    simp only [pMonomial, Function.comp]
    exact h2
  · intro b hb
    choose b' hb' using fun I => IsLocalRing.residue_surjective (R := C.S) (b I)
    funext I
    rw [← hb']
    rw [← sub_eq_zero, ← (IsLocalRing.residue C.S).map_sub, IsLocalRing.residue_eq_zero_iff, hmax]
    by_contra hne
    have hne' : Desingularization.restrict w l ((b' I - a I : C.S) : l) = 1 := le_antisymm (hle _) (not_lt.1 hne)
    have hR := C.resInd (fun J => b' J - a J) ⟨I, hne'⟩
    have hsum : (∑ J, (∏ k, C.W k ^ (J k : ℕ)) * (b' J - a J) ^ p : C.S) ∈ IsLocalRing.maximalIdeal C.S := by
      rw [← IsLocalRing.residue_eq_zero_iff]
      simp only [(IsLocalRing.residue C.S).map_finsetSum, map_mul, map_prod, map_pow, RingHom.map_sub, sub_pow_char]
      have e1 : (∑ J, (∏ k, IsLocalRing.residue C.S (C.W k) ^ (J k : ℕ)) * IsLocalRing.residue C.S (b' J) ^ p) =
          IsLocalRing.residue C.S f := by
        rw [hb]; simp only [pMonomial, Function.comp, ← hb']
      have h1 : f - ∑ I, (∏ k, C.W k ^ (I k : ℕ)) * a I ^ p ∈ IsLocalRing.maximalIdeal C.S := by
        rw [hmax]; push_cast; exact ha
      have h2 := (IsLocalRing.residue_eq_zero_iff _).2 h1
      simp only [RingHom.map_sub, (IsLocalRing.residue C.S).map_finsetSum, map_mul, map_prod, map_pow, sub_eq_zero] at h2
      simp only [mul_sub, Finset.sum_sub_distrib, e1, ← h2, sub_self]
    rw [hmax, hcoe] at hsum
    rw [hR] at hsum
    exact lt_irrefl _ hsum

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ResidueCoordPBasis

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable (p : ℕ) [Fact p.Prime]

def ExistsAdicCompletionEval : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (S : CoordinateChart p w κ l) [IsLocalRing S.S],
      (∀ x : S.S, x ∈ maximalIdeal S.S ↔ Desingularization.restrict w l (x : l) < 1) →
      ∃ ev : AdicCompletion (maximalIdeal S.S) S.S →+* Ω,
        (∀ r : S.S, ev (algebraMap S.S _ r) = ((r : l) : Ω)) ∧
        (∀ z, ev z ∈ adicCompletion w S.ambientSubring) ∧
        ∀ z ∈ (maximalIdeal S.S).map (algebraMap S.S (AdicCompletion (maximalIdeal S.S) S.S)), w (ev z) < 1

private theorem isFFinite_of_ringEquiv {κ κ' : Type u} [Field κ] [Field κ'] [CharP κ p] [CharP κ' p] (ι : κ ≃+* κ')
    (h : ThickLocalUniformization.IsFFinite κ p) : ThickLocalUniformization.IsFFinite κ' p := by
  have e : frobenius κ' p = ι.toRingHom.comp ((frobenius κ p).comp ι.symm.toRingHom) := by
    ext x; simp [frobenius_def, map_pow]
  unfold ThickLocalUniformization.IsFFinite
  rw [e]
  exact (RingHom.Finite.of_surjective _ ι.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ ι.symm.surjective))

private theorem exists_finset_fieldRange_eq_adjoin {k K F : Type u} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra.EssFiniteType k K] (Θ : K →+* F) :
    ∃ G : Finset F, (Θ.fieldRange : Set F) =
      (IntermediateField.adjoin (Θ.comp (algebraMap k K)).fieldRange (G : Set F) : Set F) := by
  classical
  have htop : ∀ z : K, z ∈ IntermediateField.adjoin k (Algebra.EssFiniteType.finset k K : Set K) := by
    intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (Algebra.EssFiniteType.submonoid k K) z
    have hb : algebraMap _ K (b : Algebra.EssFiniteType.subalgebra k K) ≠ 0 :=
      (IsLocalization.map_units K b).ne_zero
    have e : IsLocalization.mk' K a b =
        algebraMap _ K a / algebraMap _ K (b : Algebra.EssFiniteType.subalgebra k K) := by
      rw [eq_div_iff hb]; exact IsLocalization.mk'_spec K a b
    show IsLocalization.mk' K a b ∈ _
    rw [e]
    refine div_mem ?_ ?_
    · exact IntermediateField.algebra_adjoin_le_adjoin k _ a.2
    · exact IntermediateField.algebra_adjoin_le_adjoin k _ (b : Algebra.EssFiniteType.subalgebra k K).2
  refine ⟨(Algebra.EssFiniteType.finset k K).image Θ, ?_⟩
  rw [← IntermediateField.coe_toSubfield, IntermediateField.adjoin_toSubfield]
  suffices h : Θ.fieldRange = Subfield.closure (Set.range (algebraMap (Θ.comp (algebraMap k K)).fieldRange F) ∪
      (((Algebra.EssFiniteType.finset k K).image Θ : Finset F) : Set F)) by rw [h]
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    have hz := htop z
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hz
    have hm : Θ z ∈ (Subfield.closure (Set.range (algebraMap k K) ∪
        (Algebra.EssFiniteType.finset k K : Set K))).map Θ := ⟨z, hz, rfl⟩
    rw [RingHom.map_field_closure] at hm
    refine Subfield.closure_mono ?_ hm
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with ⟨c, rfl⟩ | hx
    · left
      exact ⟨⟨Θ (algebraMap k K c), c, rfl⟩, rfl⟩
    · right; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
  · rw [Subfield.closure_le]
    rintro _ (⟨⟨y, c, rfl⟩, rfl⟩ | hy)
    · exact ⟨_, rfl⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy; exact ⟨z, rfl⟩

private theorem exists_finset_fieldRange_residueField_eq_adjoin {k R F : Type u} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
    [Algebra.EssFiniteType k R] [Field F] (Θ : ResidueField R →+* F) :
    ∃ G : Finset F, (Θ.fieldRange : Set F) =
      (IntermediateField.adjoin (Θ.comp ((residue R).comp (algebraMap k R))).fieldRange (G : Set F) : Set F) := by
  have : Algebra.EssFiniteType k (ResidueField R) := inferInstanceAs (Algebra.EssFiniteType k (R ⧸ maximalIdeal R))
  have hf : Θ.comp ((residue R).comp (algebraMap k R)) = Θ.comp (algebraMap k (ResidueField R)) := by
    ext c
    show Θ _ = Θ _
    rw [IsScalarTower.algebraMap_apply k R (ResidueField R)]; rfl
  rw [hf]
  exact exists_finset_fieldRange_eq_adjoin Θ

set_option maxHeartbeats 600000 in
theorem existsCoefficientField_of_existsAdicCompletionEval (hEv : ExistsAdicCompletionEval.{u} p) : ExistsCoefficientField.{u} p := by
  intro Ω _ _ w hc κ l S hκ htriv _hcoord
  classical
  obtain ⟨hRL, hEssFiniteType, -, hle1, hmax, hspan, -⟩ := S.regm
  have := hRL
  have := hEssFiniteType
  have hcharR : CharP S.S p := charP_of_injective_algebraMap (algebraMap κ S.S).injective p
  have hcharK : CharP (ResidueField S.S) p :=
    charP_of_injective_algebraMap (algebraMap κ (ResidueField S.S)).injective p
  obtain ⟨ev, hev1, hev2, hev3⟩ := hEv Ω w hc κ l S hmax
  have hfg : (maximalIdeal S.S).FG := by
    refine ⟨Finset.univ.image (Fin.append S.x S.y), ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan
  have hcomp := AdicCompletion.isAdicComplete_self (maximalIdeal S.S) hfg
  have hnt : Nontrivial (AdicCompletion (maximalIdeal S.S) S.S) := ev.domain_nontrivial
  have hcharC : CharP (AdicCompletion (maximalIdeal S.S) S.S) p := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
    rw [← map_natCast (algebraMap S.S (AdicCompletion (maximalIdeal S.S) S.S)), CharP.cast_eq_zero, map_zero]
  let NC : Ideal (AdicCompletion (maximalIdeal S.S) S.S) :=
    (maximalIdeal S.S).map (algebraMap S.S (AdicCompletion (maximalIdeal S.S) S.S))
  let φ₀ : ResidueField S.S →+* AdicCompletion (maximalIdeal S.S) S.S ⧸ NC :=
    Ideal.quotientMap NC (algebraMap S.S _) Ideal.le_comap_map
  have hpb := ResidueCoordPBasis.isPBasis_residue_residueCoord S hle1 hmax
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := PBasisProperties.pBasisLiftUniqueOfAdicComplete p (ResidueField S.S) (AdicCompletion (maximalIdeal S.S) S.S)
    (residue S.S ∘ S.W) hpb NC hcomp φ₀ (fun i => algebraMap S.S _ (S.W i)) (fun i => rfl)
  let Θ : ResidueField S.S →+* Ω := ev.comp φ
  have hK : ∀ r : S.S, w (((r : l) : Ω) - Θ (residue S.S r)) < 1 := by
    intro r
    have hmem : algebraMap S.S _ r - φ (residue S.S r) ∈ NC := by
      rw [← Ideal.Quotient.eq]
      have e := RingHom.congr_fun hφ1 (residue S.S r)
      rw [RingHom.comp_apply] at e
      rw [e]; rfl
    have := hev3 _ hmem
    rwa [RingHom.map_sub, hev1] at this
  have hwR : ∀ x : S.ambientSubring, w (x : Ω) ≤ 1 := by
    rintro ⟨x, y, hy, rfl⟩; exact hle1 ⟨y, hy⟩
  have hΘhat : ∀ z, Θ z ∈ adicCompletion w S.ambientSubring := fun z => hev2 _
  have hΘ1 : ∀ z, Θ z ≠ 0 → w (Θ z) = 1 := by
    intro z hz
    have h1 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hwR (hΘhat z)
    have h2 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S.ambientSubring hwR (hΘhat z⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hpos : 0 < w (Θ z) := by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 hz
    by_contra hne
    have hlt : w (Θ z) < 1 := lt_of_le_of_ne h1 hne
    exact absurd h2 (not_le.2 ((one_lt_inv₀ hpos).2 hlt))
  let f : κ →+* Ω := Θ.comp ((residue S.S).comp (algebraMap κ S.S))
  refine ⟨Θ.fieldRange, f.fieldRange, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩; exact hΘhat z
  · intro k
    refine ⟨residue S.S (S.W k), ?_⟩
    show ev (φ ((residue S.S ∘ S.W) k)) = _
    rw [hφ2, hev1]
  · intro g hg
    obtain ⟨r, -, hrl⟩ := hg
    obtain ⟨N, hN⟩ := hrl 1 one_pos
    have hN' := hN N le_rfl
    obtain ⟨y, hy, hyx⟩ := (r N).2
    refine ⟨Θ (residue S.S ⟨y, hy⟩), ⟨_, rfl⟩, ?_⟩
    have e : g - Θ (residue S.S ⟨y, hy⟩) = (g - (r N : Ω)) + ((((⟨y, hy⟩ : S.S) : l) : Ω) - Θ (residue S.S ⟨y, hy⟩)) := by
      have hyx' : (((⟨y, hy⟩ : S.S) : l) : Ω) = (r N : Ω) := hyx
      rw [hyx']; ring
    rw [e]; exact w.map_add_lt hN' (hK _)
  · rintro _ ⟨c, rfl⟩; exact ⟨_, rfl⟩
  · intro a ha
    obtain ⟨c, hc⟩ := a.2
    rw [← hc] at ha ⊢
    exact hΘ1 _ ha
  · exact isFFinite_of_ringEquiv p (RingEquiv.ofBijective f.rangeRestrictField
      ⟨fun a b h => f.injective (congrArg Subtype.val h), fun ⟨y, c, hc⟩ => ⟨c, Subtype.ext hc⟩⟩) hκ
  · intro a ha
    refine ⟨f ⟨a, ha⟩, ⟨_, rfl⟩, ?_⟩
    exact hK (algebraMap κ S.S ⟨a, ha⟩)
  · rintro _ ⟨c, rfl⟩
    exact ⟨c, c.2, hK (algebraMap κ S.S c)⟩
  · exact exists_finset_fieldRange_residueField_eq_adjoin Θ

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionEvaluation

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def ValTendsto (a : ℕ → Ω) (A : Ω) : Prop := ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (a n - A) < ε

variable {w}

theorem valTendsto_unique {a : ℕ → Ω} {A B : Ω} (hA : ValTendsto w a A) (hB : ValTendsto w a B) : A = B := by
  by_contra h
  have hpos : 0 < w (A - B) := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 (sub_ne_zero.2 h)
  obtain ⟨N1, h1⟩ := hA _ hpos
  obtain ⟨N2, h2⟩ := hB _ hpos
  have e : A - B = (a (max N1 N2) - B) - (a (max N1 N2) - A) := by ring
  have := w.map_sub (a (max N1 N2) - B) (a (max N1 N2) - A)
  rw [← e] at this
  exact absurd this (not_le.2 (max_lt (h2 _ (le_max_right _ _)) (h1 _ (le_max_left _ _))))

theorem valTendsto_of_sub_lt {a b : ℕ → Ω} {A : Ω} (hA : ValTendsto w a A)
    (hab : ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w (b n - a n) < ε) : ValTendsto w b A := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hA ε hε
  obtain ⟨N2, h2⟩ := hab ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : b n - A = (b n - a n) + (a n - A) := by ring
  rw [e]
  exact w.map_add_lt (h2 n (le_of_max_le_right hn)) (h1 n (le_of_max_le_left hn))

theorem valTendsto_add {a b : ℕ → Ω} {A B : Ω} (hA : ValTendsto w a A) (hB : ValTendsto w b B) :
    ValTendsto w (fun n => a n + b n) (A + B) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hA ε hε
  obtain ⟨N2, h2⟩ := hB ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : a n + b n - (A + B) = (a n - A) + (b n - B) := by ring
  rw [e]
  exact w.map_add_lt (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn))

theorem valTendsto_mul {a b : ℕ → Ω} {A B : Ω} (hA : ValTendsto w a A) (hB : ValTendsto w b B) (ha : ∀ n, w (a n) ≤ 1)
    (hB1 : w B ≤ 1) : ValTendsto w (fun n => a n * b n) (A * B) := by
  intro ε hε
  obtain ⟨N1, h1⟩ := hA ε hε
  obtain ⟨N2, h2⟩ := hB ε hε
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : a n * b n - A * B = a n * (b n - B) + (a n - A) * B := by ring
  rw [e]
  refine w.map_add_lt ?_ ?_
  · rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (ha n)).trans_lt (h2 n (le_of_max_le_right hn))
  · rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hB1).trans_lt (h1 n (le_of_max_le_left hn))

theorem adicCompletionEval_algebraMap {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) (r : R) :
    AdicCompletion.evalₐ I n (algebraMap R (AdicCompletion I R) r) = Ideal.Quotient.mk (I ^ n) r := by
  rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq]

theorem quotient_mk_add_eq_adicCompletionEval_add {R : Type u} [CommRing R] (I : Ideal R) {L : AdicCompletion I R → ℕ → R}
    (hL : ∀ z n, Ideal.Quotient.mk (I ^ n) (L z n) = AdicCompletion.evalₐ I n z) (z1 z2 : AdicCompletion I R) (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) (L z1 n + L z2 n) = AdicCompletion.evalₐ I n (z1 + z2) := by
  rw [map_add, map_add, hL, hL]

theorem quotient_mk_mul_eq_adicCompletionEval_mul {R : Type u} [CommRing R] (I : Ideal R) {L : AdicCompletion I R → ℕ → R}
    (hL : ∀ z n, Ideal.Quotient.mk (I ^ n) (L z n) = AdicCompletion.evalₐ I n z) (z1 z2 : AdicCompletion I R) (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) (L z1 n * L z2 n) = AdicCompletion.evalₐ I n (z1 * z2) := by
  rw [map_mul, map_mul, hL, hL]

theorem quotient_mk_one_eq_adicCompletionEval_one {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) (1 : R) = AdicCompletion.evalₐ I n 1 := by
  rw [map_one, map_one]

theorem le_one_of_valTendsto {a : ℕ → Ω} {A : Ω} (hA : ValTendsto w a A) (ha : ∀ n, w (a n) ≤ 1) : w A ≤ 1 := by
  obtain ⟨N, hN⟩ := hA 1 one_pos
  have e : A = a N - (a N - A) := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (ha N) (hN N le_rfl).le)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionEvaluation

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CompletionEvaluation

variable (p : ℕ) [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem existsAdicCompletionEval : ExistsAdicCompletionEval.{u} p := by
  intro Ω _ _ w hc κ l S _ hmax
  classical
  obtain ⟨_hRL, _hE, _hF, hle1, _hm, hspan, _hd⟩ := S.regm
  let g := Fin.append S.x S.y
  let c : ℝ≥0 := Finset.univ.sup (fun i => Desingularization.restrict w l ((g i : S.S) : l))
  have hc1 : c < 1 := by
    refine (Finset.sup_lt_iff zero_lt_one).2 (fun i _ => (hmax _).1 ?_)
    rw [← hspan]; exact Ideal.subset_span (Set.mem_range_self i)
  let J : ℕ → Ideal S.S := fun n =>
    { carrier := {x | restrict w l (x : l) ≤ c ^ n}
      add_mem' := fun {a b} ha hb => by
        show Desingularization.restrict w l ((a : l) + (b : l)) ≤ c ^ n
        exact ((Desingularization.restrict w l).map_add _ _).trans (max_le ha hb)
      zero_mem' := by show Desingularization.restrict w l (0 : l) ≤ c ^ n; rw [map_zero]; exact zero_le
      smul_mem' := fun r x hx => by
        show Desingularization.restrict w l ((r : l) * (x : l)) ≤ c ^ n
        rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hle1 r)).trans hx }
  have hIJ1 : maximalIdeal S.S ≤ J 1 := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    show Desingularization.restrict w l ((g i : S.S) : l) ≤ c ^ 1
    rw [pow_one]; exact Finset.le_sup (f := fun i => Desingularization.restrict w l ((g i : S.S) : l)) (Finset.mem_univ i)
  have hMaxPowLe : ∀ n, maximalIdeal S.S ^ n ≤ J n := by
    intro n
    induction n with
    | zero => intro x _; show Desingularization.restrict w l (x : l) ≤ c ^ 0; rw [pow_zero]; exact hle1 x
    | succ n ih =>
      rw [pow_succ]
      refine Ideal.mul_le.2 (fun a ha b hb => ?_)
      have ha' : Desingularization.restrict w l (a : l) ≤ c ^ n := ih ha
      have hb' : Desingularization.restrict w l (b : l) ≤ c ^ 1 := hIJ1 hb
      show Desingularization.restrict w l ((a : l) * (b : l)) ≤ c ^ (n + 1)
      rw [map_mul, pow_succ]
      exact mul_le_mul' ha' (by rwa [pow_one] at hb')
  have hsmall : ∀ n, ∀ x ∈ maximalIdeal S.S ^ n, w ((x : l) : Ω) ≤ c ^ n := fun n x hx => hMaxPowLe n hx
  have hpow : ∀ ε : ℝ≥0, 0 < ε → ∃ N, c ^ N < ε := fun ε hε => exists_pow_lt_of_lt_one hε hc1
  have hev_small : ∀ d : ℕ → S.S, (∀ n, d n ∈ maximalIdeal S.S ^ n) →
      ∀ ε : ℝ≥0, 0 < ε → ∃ N, ∀ n, N ≤ n → w ((d n : l) : Ω) < ε := by
    intro d hd ε hε
    obtain ⟨N, hN⟩ := hpow ε hε
    refine ⟨N, fun n hn => (hsmall n _ (hd n)).trans_lt (lt_of_le_of_lt ?_ hN)⟩
    exact pow_le_pow_right_of_le_one' hc1.le hn
  obtain ⟨L, hL⟩ : ∃ L : AdicCompletion (maximalIdeal S.S) S.S → ℕ → S.S, ∀ z n,
      Ideal.Quotient.mk (maximalIdeal S.S ^ n) (L z n) = AdicCompletion.evalₐ (maximalIdeal S.S) n z :=
    ⟨fun z n => (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal S.S) n z)).choose,
      fun z n => (Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal S.S) n z)).choose_spec⟩
  have hrep : ∀ z (t : ℕ → S.S), (∀ n, Ideal.Quotient.mk (maximalIdeal S.S ^ n) (t n) =
      AdicCompletion.evalₐ (maximalIdeal S.S) n z) → ∀ n, t n - L z n ∈ maximalIdeal S.S ^ n := by
    intro z t ht n
    rw [← Ideal.Quotient.eq, hL, ht]
  have hcauchy : ∀ z n, L z (n + 1) - L z n ∈ maximalIdeal S.S ^ n := by
    intro z n
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal S.S) S.S z
    have h1 : ∀ m, L (AdicCompletion.mk _ _ s) m - s.val m ∈ maximalIdeal S.S ^ m := by
      intro m; rw [← Ideal.Quotient.eq, hL, AdicCompletion.evalₐ_mk]
    have h2 : s.val n - s.val (n + 1) ∈ maximalIdeal S.S ^ n := by
      have := s.property (Nat.le_succ n)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this
      exact this
    have e : L (AdicCompletion.mk _ _ s) (n + 1) - L (AdicCompletion.mk _ _ s) n =
        (L (AdicCompletion.mk _ _ s) (n + 1) - s.val (n + 1)) - (s.val n - s.val (n + 1)) -
          (L (AdicCompletion.mk _ _ s) n - s.val n) := by ring
    rw [e]
    refine sub_mem (sub_mem (Ideal.pow_le_pow_right (Nat.le_succ n) (h1 _)) h2) (h1 n)
  let a : AdicCompletion (maximalIdeal S.S) S.S → ℕ → Ω := fun z n => ((L z n : l) : Ω)
  have ha1 : ∀ z n, w (a z n) ≤ 1 := fun z n => hle1 (L z n)
  have hcs : ∀ z n m, n ≤ m → w (a z m - a z n) ≤ c ^ n := by
    intro z n m hnm
    have hmem : L z m - L z n ∈ maximalIdeal S.S ^ n := by
      induction m, hnm using Nat.le_induction with
      | base => rw [sub_self]; exact zero_mem _
      | succ m hm ih =>
        have e : L z (m + 1) - L z n = (L z (m + 1) - L z m) + (L z m - L z n) := by ring
        rw [e]
        exact add_mem (Ideal.pow_le_pow_right hm (hcauchy z m)) ih
    exact hsmall n _ hmem
  have hlim : ∀ z, ∃ A, ValTendsto w (a z) A := by
    intro z
    obtain ⟨A, hA⟩ := hc (a z) (fun ε hε => by
      obtain ⟨N, hN⟩ := hpow ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total n m with h | h
      · exact (hcs z n m h).trans_lt ((pow_le_pow_right_of_le_one' hc1.le hn).trans_lt hN)
      · rw [Valuation.map_sub_swap]
        exact (hcs z m n h).trans_lt ((pow_le_pow_right_of_le_one' hc1.le hm).trans_lt hN))
    exact ⟨A, hA⟩
  obtain ⟨ev0, hev0⟩ : ∃ ev0 : AdicCompletion (maximalIdeal S.S) S.S → Ω, ∀ z, ValTendsto w (a z) (ev0 z) :=
    ⟨fun z => (hlim z).choose, fun z => (hlim z).choose_spec⟩
  have hrepT : ∀ z (t : ℕ → S.S), (∀ n, Ideal.Quotient.mk (maximalIdeal S.S ^ n) (t n) =
      AdicCompletion.evalₐ (maximalIdeal S.S) n z) → ValTendsto w (fun n => ((t n : l) : Ω)) (ev0 z) := by
    intro z t ht
    refine valTendsto_of_sub_lt (hev0 z) (fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hev_small (fun n => t n - L z n) (hrep z t ht) ε hε
    exact ⟨N, fun n hn => hN n hn⟩
  have hconst : ∀ y : Ω, ValTendsto w (fun _ => y) y := fun y ε hε => ⟨0, fun n _ => by simpa using hε⟩
  have hev_of : ∀ r : S.S, ev0 (algebraMap S.S _ r) = ((r : l) : Ω) := by
    intro r
    have := hrepT (algebraMap S.S (AdicCompletion (maximalIdeal S.S) S.S) r) (fun _ => r)
      (fun n => (adicCompletionEval_algebraMap (maximalIdeal S.S) n r).symm)
    exact valTendsto_unique this (hconst _)
  have hev_add : ∀ z1 z2, ev0 (z1 + z2) = ev0 z1 + ev0 z2 := by
    intro z1 z2
    have := hrepT (z1 + z2) (fun n => L z1 n + L z2 n) (quotient_mk_add_eq_adicCompletionEval_add _ hL z1 z2)
    exact valTendsto_unique this (valTendsto_add (hev0 z1) (hev0 z2))
  have hev_mul : ∀ z1 z2, ev0 (z1 * z2) = ev0 z1 * ev0 z2 := by
    intro z1 z2
    have := hrepT (z1 * z2) (fun n => L z1 n * L z2 n) (quotient_mk_mul_eq_adicCompletionEval_mul _ hL z1 z2)
    exact valTendsto_unique this (valTendsto_mul (hev0 z1) (hev0 z2) (ha1 z1) (le_one_of_valTendsto (hev0 z2) (ha1 z2)))
  have hev_one : ev0 1 = 1 := by
    have := hrepT 1 (fun _ => 1) (fun n => quotient_mk_one_eq_adicCompletionEval_one _ n)
    have h1 := valTendsto_unique this (hconst _)
    rw [h1]; rfl
  have hev_zero : ev0 0 = 0 := by
    have := hev_add 0 0
    rw [add_zero] at this
    linear_combination -this
  have hev_le : ∀ z, w (ev0 z) ≤ 1 := fun z => le_one_of_valTendsto (hev0 z) (ha1 z)
  let ev : AdicCompletion (maximalIdeal S.S) S.S →+* Ω :=
    { toFun := ev0, map_one' := hev_one, map_mul' := hev_mul, map_zero' := hev_zero, map_add' := hev_add }
  let e : S.S →+* S.ambientSubring :=
    { toFun := fun x => ⟨((x : l) : Ω), ⟨(x : l), x.2, rfl⟩⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hIe : (maximalIdeal S.S).map e ≤ Ideal.span {x : S.ambientSubring | w (x : Ω) < 1} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact Ideal.subset_span ((hmax x).1 hx)
  refine ⟨ev, hev_of, ?_, ?_⟩
  · intro z
    refine ⟨fun n => e (L z n), fun N => ?_, fun ε hε => ?_⟩
    · rw [← e.map_sub]
      have h1 : e (L z (N + 1) - L z N) ∈ (maximalIdeal S.S ^ N).map e := Ideal.mem_map_of_mem e (hcauchy z N)
      rw [Ideal.map_pow] at h1
      exact Ideal.pow_right_mono hIe N h1
    · obtain ⟨N, hN⟩ := hev0 z ε hε
      exact ⟨N, fun n hn => by rw [Valuation.map_sub_swap]; exact hN n hn⟩
  · intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i, hi, rfl⟩
      show w (ev0 (algebraMap S.S _ i)) < 1
      rw [hev_of]; exact (hmax i).1 hi
    · show w (ev0 0) < 1
      rw [hev_zero, map_zero]; exact zero_lt_one
    · intro x y _ _ hx hy
      show w (ev0 (x + y)) < 1
      rw [hev_add]; exact w.map_add_lt hx hy
    · intro r x _ hx
      show w (ev0 (r * x)) < 1
      rw [hev_mul, map_mul]
      exact (mul_le_of_le_one_left zero_le (hev_le r)).trans_lt hx

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem existsCoefficientField (p : ℕ) [Fact p.Prime] : ExistsCoefficientField.{u} p := existsCoefficientField_of_existsAdicCompletionEval p (existsAdicCompletionEval p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
