import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricChartExistence
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsToricChartWithParams : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ1 κS : Subfield Ω) (l1 : IntermediateField κ1 Ω)
    (r c d : ℕ) (xn : Fin r → Ω) (y : Fin c → Ω) (G : Finset Ω),
    κ1 ≤ κS → IsTriviallyValued w κS → ThickLocalUniformization.IsFFinite κ1 p →
    (κS : Set Ω) = (IntermediateField.adjoin κ1 (G : Set Ω) : Set Ω) →
    (l1 : Set Ω) = (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y) : Set Ω) →
    Desingularization.MultiplicativelyIndependentValues w xn → (∀ i, w (xn i) < 1) → (∀ i, w (y i) < 1) →
    AlgebraicIndependent κS (Fin.append xn y) →
    Desingularization.rationalRank (Desingularization.restrict w l1) = r → Desingularization.residueTrdeg κ1 (Desingularization.restrict w l1) = d →
    (∃ W : Fin d → Ω, (∀ k, W k ∈ κS) ∧ AlgebraicIndependent κ1 W) →
    ∃ S1 : CoordinateChart p w κ1 l1,
      (∀ f : Ω, f ∈ S1.ambientSubring ↔ ∃ g ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range y),
        ∃ h ∈ Algebra.adjoin κS (Set.range xn ∪ Set.range y), w h = 1 ∧ f = g / h) ∧
      Set.range (S1.boundary p w) = Set.range xn ∧ Set.range (fun i => ((S1.y i : S1.S) : Ω)) = Set.range y

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.LocalMonomialization

variable {p : ℕ} [Fact p.Prime]

theorem existsToricChartWithParams : ExistsToricChartWithParams.{u} p := by
  intro Ω _ _ w κ1 κS l1 r c d xn y G hκ hTV hF hκS hl1 hVI hx1 hy1 hAI hr hd hW
  classical
  subst hr
  subst hd
  set z : Fin (Desingularization.rationalRank (Desingularization.restrict w l1) + c) → Ω := Fin.append xn y with hz
  have hz1 : ∀ j, w (z j) < 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hz, Fin.append_left]; exact hx1 i
    · rw [hz, Fin.append_right]; exact hy1 i
  have hrz : Set.range z = Set.range xn ∪ Set.range y := by
    ext f; constructor
    · rintro ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · rw [hz, Fin.append_left]; exact Or.inl ⟨i, rfl⟩
      · rw [hz, Fin.append_right]; exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd c i, by rw [hz, Fin.append_left]⟩
      · exact ⟨Fin.natAdd _ i, by rw [hz, Fin.append_right]⟩
  have hk : ∀ a : κS, a ≠ 0 → w (algebraMap κS Ω a) = 1 := fun a ha =>
    hTV a (fun h => ha (Subtype.ext h))
  obtain ⟨hreg1, -, hle1, hmax1, hspan1, hdim1⟩ := LaurentMonomials.exists_isRegularLocalRing_centerSubalgebra_adjoin (k := κS) (v := w) z hk hz1 hAI
  set R1 := centerSubalgebra w (Algebra.adjoin κS (Set.range z)) with hR1
  set B : Subalgebra κ1 Ω := Algebra.adjoin κ1 ((G : Set Ω) ∪ Set.range z) with hB
  set R2 := centerSubalgebra w B with hR2
  have hset : ∀ f : Ω, f ∈ R1 ↔ f ∈ R2 := fun f => TriviallyValuedCenter.mem_centerSubalgebra_adjoin_iff_of_isTriviallyValued w κ1 κS G hκ hTV hκS _ f
  have hmem_l1 : ∀ f : Ω, f ∈ (κS : Set Ω) ∪ Set.range xn ∪ Set.range y → f ∈ l1 := fun f hf => by
    rw [← SetLike.mem_coe, hl1]; exact IntermediateField.subset_adjoin _ _ hf
  have hSl : ∀ f ∈ κS, f ∈ l1 := fun f hf => hmem_l1 f (Or.inl (Or.inl hf))
  have hzl : ∀ j, z j ∈ l1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [hz, Fin.append_left]; exact hmem_l1 _ (Or.inl (Or.inr ⟨i, rfl⟩))
    · rw [hz, Fin.append_right]; exact hmem_l1 _ (Or.inr ⟨i, rfl⟩)
  have hGS : ∀ g ∈ (G : Set Ω), g ∈ κS := fun g hg => by
    rw [← SetLike.mem_coe, hκS]; exact IntermediateField.subset_adjoin _ _ hg
  have hBl : B ≤ l1.toSubalgebra := by
    rw [hB, Algebra.adjoin_le_iff]
    rintro f (hf | ⟨j, rfl⟩)
    · exact hSl f (hGS f hf)
    · exact hzl j
  have hR2l : ∀ f ∈ R2, f ∈ l1 := by
    rintro _ ⟨g, hg, h, hh, -, rfl⟩
    exact l1.div_mem (hBl hg) (hBl hh)
  set R' : Subalgebra κ1 l1 := R2.comap l1.val with hR'
  let e : R' ≃+* R1 :=
    { toFun := fun x => ⟨((x : l1) : Ω), (hset _).2 x.2⟩
      invFun := fun f => ⟨⟨f, hR2l _ ((hset _).1 f.2)⟩, (hset _).1 f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let e2 : R' ≃ₐ[κ1] R2 :=
    { toFun := fun x => ⟨((x : l1) : Ω), x.2⟩
      invFun := fun f => ⟨⟨f, hR2l _ f.2⟩, f.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hreg' : IsRegularLocalRing R' := IsRegularLocalRing.of_ringEquiv e.symm
  haveI : IsLocalRing R' := inferInstance
  set Gz : Finset Ω := G ∪ Finset.univ.image z with hGz
  have hGzc : ((Gz : Set Ω)) = (G : Set Ω) ∪ Set.range z := by
    rw [hGz, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hBfg : B.FG := ⟨Gz, by rw [hGzc]⟩
  have hEss : Algebra.EssFiniteType κ1 R' :=
    (Algebra.EssFiniteType.iff_of_algEquiv e2).2 (Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.essFiniteType_centerSubalgebra hBfg)
  have hR1S : ∀ f ∈ κS, f ∈ R1 := fun f hf =>
    le_centerSubalgebra _ (Subalgebra.algebraMap_mem (Algebra.adjoin κS (Set.range z)) (⟨f, hf⟩ : κS))
  have hzR1 : ∀ j, z j ∈ R1 := fun j => le_centerSubalgebra _ (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hfr : IsFractionRing R' l1 := Desingularization.LogResolution.LocalUniformizationCharts.CenterSubalgebraMonomials.isFractionRing_of_forall_eq_div fun f => by
    have hf : (f : Ω) ∈ (IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y)).toSubfield := by
      show (f : Ω) ∈ ((IntermediateField.adjoin κ1 ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y) :
        IntermediateField κ1 Ω) : Set Ω)
      rw [← hl1]; exact f.2
    rw [IntermediateField.adjoin_toSubfield] at hf
    have hcl : Subfield.closure (Set.range (algebraMap κ1 Ω) ∪ ((κS : Set Ω) ∪ Set.range xn ∪ Set.range y)) ≤
        Subfield.closure (R1 : Set Ω) := by
      apply Subfield.closure_mono
      rintro g (⟨a, rfl⟩ | ((hg | ⟨i, rfl⟩) | ⟨i, rfl⟩))
      · exact hR1S _ (hκ a.2)
      · exact hR1S _ hg
      · have := hzR1 (Fin.castAdd c i); rwa [hz, Fin.append_left] at this
      · have := hzR1 (Fin.natAdd _ i); rwa [hz, Fin.append_right] at this
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hcl hf)
    have hcR : Subring.closure (R1 : Set Ω) = R1.toSubring := Subring.closure_eq R1.toSubring
    rw [hcR] at ha hb
    have ha2 := (hset a).1 ha
    have hb2 := (hset b).1 hb
    by_cases hb0 : b = 0
    · refine ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, ?_⟩
      apply Subtype.ext
      rw [← hab, hb0]; simp
    · refine ⟨⟨a, hR2l a ha2⟩, ha2, ⟨b, hR2l b hb2⟩, hb2, fun h => hb0 (congrArg Subtype.val h), ?_⟩
      apply Subtype.ext
      rw [IntermediateField.coe_div]; exact hab.symm
  have hle' : ∀ f : R', Desingularization.restrict w l1 (f : l1) ≤ 1 := fun f => hle1 (e f)
  have hmax' : ∀ f : R', f ∈ IsLocalRing.maximalIdeal R' ↔ Desingularization.restrict w l1 (f : l1) < 1 := by
    intro f
    have := hmax1 (e f)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] at this
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact this
  have hzR' : ∀ j, z j ∈ R2 := fun j => (hset _).1 (hzR1 j)
  let zR : Fin (Desingularization.rationalRank (Desingularization.restrict w l1) + c) → R' := fun j => ⟨⟨z j, hR2l _ (hzR' j)⟩, hzR' j⟩
  let x : Fin (Desingularization.rationalRank (Desingularization.restrict w l1)) → R' := fun i => zR (Fin.castAdd c i)
  let yS : Fin c → R' := fun i => zR (Fin.natAdd _ i)
  have happ : Fin.append x yS = zR := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  have hspan' : Ideal.span (Set.range (Fin.append x yS)) = IsLocalRing.maximalIdeal R' := by
    rw [happ]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact (hmax' _).2 (hz1 j)
    · intro f hf
      have h1 : e f ∈ IsLocalRing.maximalIdeal R1 := (hmax1 _).2 ((hmax' f).1 hf)
      rw [← hspan1] at h1
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
      refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => e.symm (a j), ?_⟩
      apply e.injective
      rw [← ha]
      change e.toRingHom (∑ j, _) = _
      rw [e.toRingHom.map_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, smul_eq_mul, map_mul]
      change e (e.symm (a j)) * e (zR j) = _
      rw [RingEquiv.apply_symm_apply]
      rfl
  have hdim' : ringKrullDim R' = ((Desingularization.rationalRank (Desingularization.restrict w l1) + c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e, hdim1]
  have regm : Desingularization.IsRegularLocalModel (Desingularization.restrict w l1) R' (Fin.append x yS) :=
    ⟨hreg', hEss, hfr, hle', hmax', hspan', hdim'⟩
  set B' : Subalgebra κ1 l1 := B.comap l1.val with hB'
  have hB'fg : B'.FG := by
    refine ⟨Gz.subtype (· ∈ l1), ?_⟩
    apply Subalgebra.map_injective (f := l1.val) Subtype.val_injective
    rw [AlgHom.map_adjoin]
    have h1 : (l1.val '' ((Gz.subtype (· ∈ l1) : Finset l1) : Set l1)) = (Gz : Set Ω) := by
      ext f; constructor
      · rintro ⟨g, hg, rfl⟩; exact (Finset.mem_subtype.1 hg)
      · intro hf
        refine ⟨⟨f, hBl (Algebra.subset_adjoin (by rw [← hGzc]; exact hf))⟩, Finset.mem_subtype.2 hf, rfl⟩
    rw [h1, hGzc]
    ext f; constructor
    · intro hf; exact ⟨⟨f, hBl hf⟩, hf, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
  have hloc : ∀ f : l1, f ∈ R' ↔ ∃ g ∈ B', ∃ h ∈ B', Desingularization.restrict w l1 h = 1 ∧ f = g / h := by
    intro f
    constructor
    · rintro ⟨g, hg, h, hh, h1, hf⟩
      refine ⟨⟨g, hBl hg⟩, hg, ⟨h, hBl hh⟩, hh, h1, Subtype.ext ?_⟩
      rw [IntermediateField.coe_div]; exact hf
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      exact ⟨g, hg, h, hh, h1, by show ((g / h : l1) : Ω) = (g : Ω) / h; rw [IntermediateField.coe_div]⟩
  obtain ⟨W0, hW0S, hW0I⟩ := hW
  have hW0l : ∀ k, W0 k ∈ R2 := fun k => (hset _).1 (hR1S _ (hW0S k))
  let Wc : Fin (Desingularization.residueTrdeg κ1 (Desingularization.restrict w l1)) → R' := fun k => ⟨⟨W0 k, hR2l _ (hW0l k)⟩, hW0l k⟩
  have hWI : Desingularization.AlgebraicIndependentResidues κ1 (Desingularization.restrict w l1) (fun k => ((Wc k : R') : l1)) := by
    refine (algebraicIndependentResidues_restrict_iff _).2 fun P hP => ?_
    have hne : MvPolynomial.aeval W0 P ≠ 0 := by
      intro h0
      apply hP
      apply (algebraicIndependent_iff_injective_aeval).1 hW0I
      rw [h0, map_zero]
    have hmemS : MvPolynomial.aeval W0 P ∈ κS := by
      have h1 : MvPolynomial.aeval W0 P ∈ (Algebra.adjoin κ1 (Set.range W0)).toSubring := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
      rw [Algebra.adjoin_eq_ring_closure] at h1
      refine (Subring.closure_le (t := κS.toSubring)).2 ?_ h1
      rintro f (⟨a, rfl⟩ | ⟨k, rfl⟩)
      · exact hκ a.2
      · exact hW0S k
    exact hTV ⟨_, hmemS⟩ hne
  have hVI' : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w l1) (fun i => ((x i : R') : l1)) := (multiplicativelyIndependentValues_restrict_iff _).2 (by
    refine cast ?_ hVI
    congr 1
    funext i
    show xn i = z (Fin.castAdd c i)
    rw [hz, Fin.append_left])
  have hchart : Desingularization.IsValuationChart (Desingularization.restrict w l1) R' x := ⟨⟨c, yS, regm⟩, hVI', Wc, hWI⟩
  obtain ⟨s', Wr, hWr⟩ := ResidueCoordPBasis.exists_isPBasis_residue p (k := κ1) (R := R') hF
  let vR : R' → ℝ≥0 := fun f => Desingularization.restrict w l1 (f : l1)
  have hcoe : ∀ (a : (Fin s' → Fin p) → R'),
      ((∑ I, (∏ k, Wr k ^ (I k : ℕ)) * a I ^ p : R') : l1) =
        ∑ I, (∏ k, ((Wr k : R') : l1) ^ (I k : ℕ)) * ((a I : R') : l1) ^ p := by
    intro a; push_cast; rfl
  let C : CoordinateChart p w κ1 l1 :=
    { B := B', S := R', x := x, c := c, y := yS, s := s', W := Wr
      fg := hB'fg
      loc := hloc
      chart := hchart
      regm := regm
      resInd := fun a ha => by
        rw [← hcoe]; exact ResidueCoordPBasis.apply_sum_prod_mul_pow_eq_one_of_isPBasis p vR hle' hmax' Wr hWr a ha
      resSpan := fun f => by
        obtain ⟨a, ha⟩ := ResidueCoordPBasis.exists_apply_sub_sum_prod_mul_pow_lt_one p vR hmax' Wr hWr f
        exact ⟨a, by rw [← hcoe]; exact ha⟩ }
  refine ⟨C, fun f => ?_, ?_, ?_⟩
  · rw [← hrz]
    change f ∈ R'.map l1.val ↔ f ∈ R1
    constructor
    · rintro ⟨g, hg, rfl⟩; exact (hset _).2 hg
    · intro hf; exact ⟨⟨f, hR2l _ ((hset _).1 hf)⟩, (hset _).1 hf, rfl⟩
  · ext f; constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      show xn i = z (Fin.castAdd c i)
      rw [hz, Fin.append_left]
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      show z (Fin.castAdd c i) = xn i
      rw [hz, Fin.append_left]
  · ext f; constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      show y i = z (Fin.natAdd _ i)
      rw [hz, Fin.append_right]
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      show z (Fin.natAdd _ i) = y i
      rw [hz, Fin.append_right]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
