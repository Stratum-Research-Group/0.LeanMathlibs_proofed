import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ValuationLeOneSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.AlgebraMapSupport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsCubeGaussExtension
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsCubeGaussExtension (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hP : ValuationPointProperties vk) (hM : ModelProperties vk) (hG : GaussNormProperties vk) :
    ExistsCubeGaussExtension vk := by
  intro A B i ι _ v N hC w hw r hrq
  have hX : IsSeparatedVariety A.F.X := A.F.var
  obtain ⟨hwX, hw1, R, hRX, hcen⟩ := hw
  have hv := hC.indep
  have hv0 : ∀ a, v a ≠ 0 := fun a => hv.ne_zero a
  have hopen : IsOpenSubspace A.F.X A.F.X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hnm : 0 < A.idealNorm A.F.π w :=
    hM.pos (hM.self A.F).1 hopen A.F.idl (hM.self A.F).2.2.2 ⟨hwX, hw1, R, hRX, hcen⟩
  have hrpos : ∀ a, 0 < r a := fun a => lt_of_lt_of_le (pow_pos hnm _) (hrq a).1
  have hpow : ∀ n, ∀ f ∈ idealPow A.F.π n R, w.v f ≤ A.idealNorm A.F.π w ^ n := by
    intro n f hf
    have hJ : IsCoherentIdealSheaf A.F.X (idealPow A.F.π n) := (hI.ops A.F.idl A.F.idl).2.2.1 n
    obtain ⟨-, -, T, hTf, ⟨t, htT, -⟩, hJT⟩ := hI.at_pt hopen hJ hRX
    have hTR : T ⊆ R := fun t ht => (hI.at_pt hopen hJ hRX).1 (by erw [hJT]; exact Submodule.subset_span ht)
    have h1 := (hP.norm hX hRX hcen hTf ⟨t, htT⟩ hTR hJT).2 f hf
    have h2 := (hP.norm_ops hX A.F.idl A.F.idl ⟨R, hRX, hcen⟩).2.2.1 n
    exact h1.trans (le_of_eq h2)
  have hRw : R ≤ w.R := hcen.1
  have hsubR : A.F.π R ⊆ R := ideal_subset_of_mem hB hV hX A.F.idl hRX
  have hsubW : A.F.π w.R ⊆ w.R := ideal_subset_of_mem hB hV hX A.F.idl hwX
  set D : Subalgebra vk.integer B.K := Algebra.adjoin vk.integer ((R.map (i.restrictScalars vk.integer) : Set B.K) ∪ Set.range v ∪
    ⋃ a, (fun f => i f / v a) '' idealPow A.F.π (N a) R) with hDdef
  have hgen3 : ∀ a, ∀ f ∈ idealPow A.F.π (N a) R, i f / v a ∈ D := fun a f hf =>
    Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨a, f, hf, rfl⟩))
  have hgen1 : ∀ f ∈ R, i f ∈ D := fun f hf => Algebra.subset_adjoin (Or.inl (Or.inl ((map_mem_map_iff i R f).2 hf)))
  have hgen2 : ∀ a, v a ∈ D := fun a => Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
  have hDE : D ≤ laurentRingAway i w.R v := by
    apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | hx)
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
      exact map_mem_laurentRingAway i w.R v (hRw hf)
    · exact mem_laurentRingAway i w.R v a
    · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
      show i f / v a ∈ _
      erw [div_eq_mul_inv]
      exact mul_mem (map_mem_laurentRingAway i w.R v (hRw (idealPow_subset hsubR _ hf))) (inv_mem_laurentRingAway i w.R v hv0 a)
  have hDL : ∀ x ∈ D, IsInLaurentRing i w v x := fun x hx => laurentRingAway_le_laurentSubalgebra i w v hv0 (hDE hx)
  have hvinv : ∀ a, gaussSeminorm i w v r (v a)⁻¹ = (r a)⁻¹ := by
    intro a
    have e := gaussSeminorm_mul hv hrpos (isInLaurentRing_generator (i := i) (w := w) a) (isInLaurentRing_generator_inv hv0 a)
    erw [mul_inv_cancel₀ (hv0 a), gaussSeminorm_one hv hrpos, gaussSeminorm_generator hv hrpos] at e
    exact eq_inv_of_mul_eq_one_right e.symm
  have hle1 : ∀ x ∈ D, gaussSeminorm i w v r x ≤ 1 := by
    let T1 : Subalgebra vk.integer B.K :=
      { carrier := {x | IsInLaurentRing i w v x ∧ gaussSeminorm i w v r x ≤ 1}
        mul_mem' := fun {x y} hx hy => ⟨isInLaurentRing_mul hx.1 hy.1, by
          erw [gaussSeminorm_mul hv hrpos hx.1 hy.1]; exact mul_le_one₀ hx.2 (gaussSeminorm_nonneg hv hrpos y) hy.2⟩
        add_mem' := fun {x y} hx hy => ⟨isInLaurentRing_add hx.1 hy.1, (gaussSeminorm_add_le hv hrpos hx.1 hy.1).trans (max_le hx.2 hy.2)⟩
        algebraMap_mem' := fun c => by
          show IsInLaurentRing i w v (algebraMap vk.integer B.K c) ∧ gaussSeminorm i w v r (algebraMap vk.integer B.K c) ≤ 1
          rw [← (i.restrictScalars vk.integer).commutes c]
          show IsInLaurentRing i w v (i (algebraMap vk.integer A.K c)) ∧ gaussSeminorm i w v r (i (algebraMap vk.integer A.K c)) ≤ 1
          exact ⟨isInLaurentRing_map_of_mem (Subalgebra.algebraMap_mem _ c),
            by erw [gaussSeminorm_map_of_mem hv hrpos (Subalgebra.algebraMap_mem _ c)]; exact toFun_algebraMap_le_one w c⟩ }
    have hDT : D ≤ T1 := by
      apply Algebra.adjoin_le
      rintro x ((hx | ⟨a, rfl⟩) | hx)
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
        exact ⟨isInLaurentRing_map_of_mem (hRw hf), by erw [gaussSeminorm_map_of_mem hv hrpos (hRw hf)]; exact (hcen.2 f hf).1⟩
      · exact ⟨isInLaurentRing_generator a, by erw [gaussSeminorm_generator hv hrpos]; exact (hrq a).2⟩
      · obtain ⟨a, f, hf, rfl⟩ := Set.mem_iUnion.1 hx
        have hfw : f ∈ w.R := hRw (idealPow_subset hsubR _ hf)
        show IsInLaurentRing i w v (i f / v a) ∧ gaussSeminorm i w v r (i f / v a) ≤ 1
        erw [div_eq_mul_inv]
        refine ⟨isInLaurentRing_mul (isInLaurentRing_map_of_mem hfw) (isInLaurentRing_generator_inv hv0 a), ?_⟩
        erw [gaussSeminorm_mul hv hrpos (isInLaurentRing_map_of_mem hfw) (isInLaurentRing_generator_inv hv0 a), gaussSeminorm_map_of_mem hv hrpos hfw, hvinv, ← div_eq_mul_inv]
        exact (div_le_one (hrpos a)).2 ((hpow _ f hf).trans (hrq a).1)
    exact fun x hx => (hDT hx).2
  have hSN : IsBoundedMulSeminorm D (gaussSeminorm i w v r) :=
    ⟨gaussSeminorm_nonneg hv hrpos, gaussSeminorm_zero hv hrpos, gaussSeminorm_one hv hrpos,
      fun x hx y hy => gaussSeminorm_mul hv hrpos (hDL x hx) (hDL y hy),
      fun x hx y hy => gaussSeminorm_add_le hv hrpos (hDL x hx) (hDL y hy), hle1⟩
  have hνk : ∀ c : k, gaussSeminorm i w v r (algebraMap k B.K c) = w.v (algebraMap k A.K c) := fun c => by
    rw [← i.commutes c]; exact gaussSeminorm_map_of_mem hv hrpos (SeminormPoint.algebraMap_mem_support w c)
  have htriv : (∀ c : k, algebraMap k B.K c ∈ D → gaussSeminorm i w v r (algebraMap k B.K c) = ((vk c : NNReal) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → algebraMap k B.K c ∈ D → gaussSeminorm i w v r (algebraMap k B.K c) = 1 := by
    rcases w.triv with h | h
    · exact Or.inl fun c _ => (hνk c).trans (h c)
    · exact Or.inr fun c hc _ => (hνk c).trans (h c hc)
  obtain ⟨η, hηD, hην, -, -, -, -⟩ := hG.exists_pt hSN htriv
  have hlocη := ((hB.spec_iff).1 hηD).2
  have hDη : D ≤ η.R := hlocη.1
  have hunitD : ∀ z ∈ D, gaussSeminorm i w v r z ≠ 0 → IsUnitIn η.R z := by
    intro z hz h0
    by_contra hn
    exact h0 (by erw [← hην z hz]; exact (η.supp z (hDη hz)).2 hn)
  have hWR : w.R ∈ spec R := (hV.gen hX hRX).2 ⟨hwX, hRw⟩
  have hlocW := ((hB.spec_iff).1 hWR).2
  have hνpos : ∀ f ∈ w.R, IsUnitIn w.R f → gaussSeminorm i w v r (i f) ≠ 0 := by
    intro f hf hu h0
    erw [gaussSeminorm_map_of_mem hv hrpos hf] at h0
    exact ((w.supp f hf).1 h0) hu
  have hEη : laurentRingAway i w.R v ≤ η.R := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · refine (sup_le (fun y hy => ?_) (Algebra.adjoin_le ?_) :
        w.R.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer (Set.range v) ≤ η.R) hx
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy
        obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocW.2 f hf
        have hu := hunitD (i b) (hgen1 b hb) (hνpos b (hRw hb) hbu)
        show i (a / b) ∈ η.R
        erw [map_div₀, div_eq_mul_inv]
        exact mul_mem (hDη (hgen1 a ha)) hu.2.2
      · rintro _ ⟨a, rfl⟩
        exact hDη (hgen2 a)
    · erw [Set.mem_singleton_iff] at hx
      erw [hx]
      have hm : (∏ a, v a) ∈ D := prod_mem fun a _ => hgen2 a
      have hmν : gaussSeminorm i w v r (∏ a, v a) ≠ 0 := by
        have e := gaussSeminorm_aeval hv hrpos (i := i) (w := w) (∏ a, MvPolynomial.X a)
        erw [aeval_prod_X, weightedGaussNorm_coeffSeminorm_prod_X hrpos] at e
        erw [e]; exact (Finset.prod_pos fun a _ => hrpos a).ne'
      exact (hunitD _ hm hmν).2.2
  have hηE : η.R ∈ spec (laurentRingAway i w.R v) := hB.mid hηD hDE hEη
  have hηνE : ∀ x ∈ laurentRingAway i w.R v, η.v x = gaussSeminorm i w v r x := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hlocη.2 x (hEη hx)
    have hb0 : η.v b ≠ 0 := fun h0 => hbu.2.1 (by
      by_contra hb0'; exact ((η.supp b hbu.1).1 h0) hbu)
    have e1 : η.v (a / b) * η.v b = η.v a := by
      erw [← η.mul _ (hEη hx) _ hbu.1, div_mul_cancel₀ _ hbu.2.1]
    have e2 : gaussSeminorm i w v r (a / b) * gaussSeminorm i w v r b = gaussSeminorm i w v r a := by
      erw [← gaussSeminorm_mul hv hrpos (laurentRingAway_le_laurentSubalgebra i w v hv0 hx) (hDL b hb), div_mul_cancel₀ _ hbu.2.1]
    erw [hην a ha] at e1
    erw [hην b hb] at e1 hb0
    exact mul_right_cancel₀ hb0 (e1.trans e2.symm)
  have hvi : ∀ f ∈ w.R, η.v (i f) = w.v f := fun f hf =>
    (hηνE _ (map_mem_laurentRingAway i w.R v hf)).trans (gaussSeminorm_map_of_mem hv hrpos hf)
  have hunitW : ∀ f ∈ w.R, IsUnitIn η.R (i f) → IsUnitIn w.R f := by
    intro f hf hu
    by_contra hn
    have h0 := (w.supp f hf).2 hn
    erw [← hvi f hf] at h0
    exact ((η.supp _ hu.1).1 h0) hu
  have hcomap : ∀ f, i f ∈ η.R ↔ f ∈ w.R := fun f =>
    ⟨fun h => mem_of_apply_mem_of_mem_spec hB i w.R v hv hηE hunitW h, fun h => hEη (map_mem_laurentRingAway i w.R v h)⟩
  have hres : ∀ f, w.v f = η.v (i f) := by
    intro f
    by_cases hf : f ∈ w.R
    · exact (hvi f hf).symm
    · erw [w.junk f hf, η.junk (i f) (fun h => hf ((hcomap f).1 h))]
  have hdom : Dominates η.R (w.R.map (i.restrictScalars vk.integer)) := by
    refine ⟨fun y hy => hEη (sup_adjoin_le_laurentRingAway i w.R v ((le_sup_left : w.R.map (i.restrictScalars vk.integer) ≤ _) hy)), fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy1
    have hnu : ¬ IsUnitIn w.R f := fun hu => hy2 ((isUnitIn_map_iff i w.R f).2 hu)
    have h0 : η.v (i f) = 0 := by erw [hvi f hf]; exact (w.supp f hf).2 hnu
    exact ⟨hEη (map_mem_laurentRingAway i w.R v hf), (η.supp _ (hEη (map_mem_laurentRingAway i w.R v hf))).1 h0⟩
  have hWpt : IsPoint w.R := by
    obtain ⟨A₀, hA₀, hWA, -⟩ := hV.pt hX hwX
    exact ⟨A₀, hA₀, hWA⟩
  have hnorm := mem_laurentRingAway_of_isIntegral i v hB hWpt hv hC.gen
  have hηB : η.R ∈ B.F.X := by
    erw [hC.X_eq]
    refine ⟨w.R, hwX, hdom, ?_⟩
    show η.R ∈ spec (cubeChart i w.R A.F.π v N)
    erw [cubeChart_eq_laurentRingAway i v N hsubW hw1 hv0 hnorm]
    exact hηE
  have hπη : (1 : B.K) ∈ B.F.π η.R := by
    erw [hC.π_eq _ hηB]
    exact Submodule.subset_span ⟨w.R, hwX, hdom, 1, hw1, (map_one i).symm⟩
  have hQE : cubeChart i R A.F.π v N ≤ laurentRingAway i w.R v :=
    Algebra.adjoin_le fun x hx => hnorm x (isIntegral_mono hDE hx)
  have hQη : cubeChart i R A.F.π v N ≤ η.R := hQE.trans hEη
  have hQ1 : ∀ x ∈ cubeChart i R A.F.π v N, η.v x ≤ 1 := by
    have hle : cubeChart i R A.F.π v N ≤ valuationLeOneSubalgebra η := by
      apply Algebra.adjoin_le
      intro x hx
      have hxη : x ∈ η.R := hQη (Algebra.subset_adjoin hx)
      exact ⟨hxη, toFun_le_one_of_isIntegral η hDη (fun y hy => by erw [hην y hy]; exact hle1 y hy) hxη hx⟩
    exact fun x hx => (hle hx).2
  obtain ⟨R', hR'Q, hcR'⟩ := hP.cen_ex hQη hQ1
  have hQR' : cubeChart i R A.F.π v N ≤ R' := ((hB.spec_iff).1 hR'Q).2.1
  have hR'B : R' ∈ B.F.X := by
    erw [hC.X_eq]
    refine ⟨R, hRX, ⟨fun y hy => hQR' (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl hy)))),
      fun y hy => ?_⟩, hR'Q⟩
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hy1
    have hnu : ¬ IsUnitIn R f := fun hu => hy2 ((isUnitIn_map_iff i R f).2 hu)
    have hlt : w.v f < 1 := (hcen.2 f hf).2.2 hnu
    have hmem : i f ∈ R' := hQR' (le_normalization _ (hgen1 f hf))
    erw [hres f] at hlt
    exact ⟨hmem, (hcR'.2 (i f) hmem).2.1 hlt⟩
  refine ⟨η, ⟨hηB, hπη, R', hR'B, hcR'⟩, ⟨?_, hres⟩, fun a => ?_⟩
  · ext f
    exact (hcomap f).symm
  · erw [hην (v a) (hgen2 a), gaussSeminorm_generator hv hrpos]
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
