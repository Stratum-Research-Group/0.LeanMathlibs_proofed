import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayProducts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LogRegularDivisors
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhood

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_localizationAt (A : Subalgebra k K) (q : Ideal A) : A ≤ localizationAt A q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h; exact le_localizationAt A q

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {x y : K} (hx : x ∈ nonUnitsIn O) (hy : y ∈ O) : x * y ∈ nonUnitsIn O := by
  refine ⟨mul_mem hx.1 hy, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · intro h0; exact hu.2.1 (by rw [h0, zero_mul])
  · have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
    have hy0 : y ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
    have : x⁻¹ = y * (x * y)⁻¹ := by field_simp
    rw [this]; exact mul_mem hy hu.2.2

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, IsUnitIn R (g i)) :
    IsUnitIn R (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_not_mem_nonUnitsIn {O : Subalgebra k K} {b : K} (hb : b ∈ O) (hn : b ∉ nonUnitsIn O) : IsUnitIn O b := by
  by_contra h; exact hn ⟨hb, h⟩

theorem localizationAt_le_of_forall_mem_nonUnitsIn {B O : Subalgebra k K} {q : Ideal B} (hBO : B ≤ O)
    (h : ∀ b : B, (b : K) ∈ nonUnitsIn O → b ∈ q) : localizationAt B q ≤ O := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hBO hx
  · exact (isUnitIn_of_not_mem_nonUnitsIn (hBO b.2) fun hn => hb (h b hn)).2.2

theorem le_of_mem_spec_of_forall_not_isUnitIn {B O R : Subalgebra k K} (hR : R ∈ spec B) (hBO : B ≤ O)
    (h : ∀ s ∈ B, s ∈ nonUnitsIn O → ¬ IsUnitIn R s) : R ≤ O := by
  obtain ⟨q, hq, rfl⟩ := hR
  refine localizationAt_le_of_forall_mem_nonUnitsIn hBO fun b hb => ?_
  by_contra hbq
  exact h b b.2 hb (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.isUnitIn_localizationAt hbq)

theorem isOpenSubspace_setOf_forall_not_le (hB : ChartAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W) {Ds : Set (Subalgebra k K)} (hD : Ds.Finite) :
    IsOpenSubspace {R ∈ W | ∀ O ∈ Ds, ¬ R ≤ O} W := by
  classical
  refine ⟨Set.sep_subset _ _, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := hW
  have hRW := hR.1
  rw [hX] at hRW
  obtain ⟨B, hBs, hRB⟩ := Set.mem_iUnion₂.1 hRW
  have hBW : spec B ⊆ W := by rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hBs
  have hT : {O ∈ Ds | B ≤ O}.Finite := hD.subset (Set.sep_subset _ _)
  have hex : ∀ O ∈ {O ∈ Ds | B ≤ O}, ∃ s ∈ B, s ∈ nonUnitsIn O ∧ IsUnitIn R s := by
    rintro O ⟨hO, hBO⟩
    by_contra hcon
    push Not at hcon
    exact hR.2 O hO (le_of_mem_spec_of_forall_not_isUnitIn hRB hBO fun s hs hn hu => hcon s hs hn hu)
  choose! g hgB hgN hgU using hex
  set T := hT.toFinset with hTdef
  have hmem : ∀ O, O ∈ T ↔ O ∈ Ds ∧ B ≤ O := fun O => by simp [T]
  have hfB : (∏ O ∈ T, g O) ∈ B := prod_mem fun O hO => hgB O ((hmem O).1 hO)
  have hfU : IsUnitIn R (∏ O ∈ T, g O) := isUnitIn_prod T g fun O hO => hgU O ((hmem O).1 hO)
  have hPr : ∀ R' ∈ spec B, away B (∏ O ∈ T, g O) ≤ R' → ∀ O ∈ Ds, ¬ R' ≤ O := by
    intro R' hR' hle O hO hRO
    have hBO : B ≤ O := (le_of_mem_spec hR').trans hRO
    have hMemTubeSet : O ∈ T := (hmem O).2 ⟨hO, hBO⟩
    have hinv : (∏ O ∈ T, g O)⁻¹ ∈ O := hRO (hle (Algebra.subset_adjoin (Or.inr rfl)))
    have hg0 : g O ≠ 0 := (hgU O ⟨hO, hBO⟩).2.1
    have hP : (∏ O' ∈ T.erase O, g O') ∈ O :=
      prod_mem fun O' hO' => hBO (hgB O' ((hmem O').1 (Finset.mem_of_mem_erase hO')))
    have he : ∏ O ∈ T, g O = g O * ∏ O' ∈ T.erase O, g O' := (Finset.mul_prod_erase T g hMemTubeSet).symm
    have hP0 : (∏ O' ∈ T.erase O, g O') ≠ 0 := by
      intro h0; apply hfU.2.1; rw [he, h0, mul_zero]
    have hgi : (g O)⁻¹ = (∏ O' ∈ T.erase O, g O') * (∏ O ∈ T, g O)⁻¹ := by
      rw [he, mul_inv]; field_simp
    exact (hgN O ⟨hO, hBO⟩).2 ⟨hBO (hgB O ⟨hO, hBO⟩), hg0, by rw [hgi]; exact mul_mem hP hinv⟩
  obtain ⟨hc, hRa, hsub⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LexGrading.isNormalAffineChart_away_of_isUnitIn hB (hs B hBs) hBW hRB hfB hfU
    (fun R' => ∀ O ∈ Ds, ¬ R' ≤ O) hPr
  exact ⟨_, hc, hRa, hsub⟩

theorem point_le_of_toFun_eq_zero {W : PointSpace k K} (hW : IsNormalVariety W) {A O : Subalgebra k K} (hAW : spec A ⊆ W) (w : LocalSeminorm k K)
    (hwW : w.R ∈ W) {R : Subalgebra k K} (hRA : R ∈ spec A) (c : w.IsCentredAt R) (hAO : A ≤ O)
    (h0 : ∀ a ∈ A, a ∈ nonUnitsIn O → w.v a = 0) : w.R ≤ O := by
  have AR : A ≤ w.R := (le_of_mem_spec hRA).trans c.1
  let q : Ideal A :=
    { carrier := {x | w.v (x : K) = 0}
      add_mem' := fun {x y} hx hy => le_antisymm
        (by have := w.add _ (AR x.2) _ (AR y.2); simp only [Set.mem_ofPred_eq] at hx hy;
            push_cast; rw [hx, hy, max_self] at this; exact this) (w.nonneg _)
      zero_mem' := by show w.v ((0 : A) : K) = 0; simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.toFun_zero]
      smul_mem' := fun a x hx => by
        show w.v ((a * x : A) : K) = 0
        simp only [Set.mem_ofPred_eq] at hx
        push_cast; rw [w.mul _ (AR a.2) _ (AR x.2), hx, mul_zero] }
  have hq : q.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have : (1 : A) ∈ q := h ▸ Submodule.mem_top
      have e : w.v ((1 : A) : K) = 0 := this
      simp [w.one] at e
    · have e : w.v ((x * y : A) : K) = 0 := hxy
      push_cast at e; rw [w.mul _ (AR x.2) _ (AR y.2)] at e
      rcases mul_eq_zero.1 e with h | h
      · exact Or.inl h
      · exact Or.inr h
  have RqW : localizationAt A q ∈ W := hAW ⟨q, hq, rfl⟩
  have le1 : localizationAt A q ≤ w.R := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact AR hx
    · exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_of_toFun_ne_zero (AR b.2) hb).2.2
  have nu : nonUnitsIn (localizationAt A q) ⊆ nonUnitsIn w.R := by
    rintro f ⟨hf, hn⟩
    refine ⟨le1 hf, fun hu => hn ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff hq).1 hf
    have hb0 : (b : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.coe_ne_zero_of_not_mem hb
    have ha : a ∉ q := by
      intro ha
      have e : w.v ((a : K) / b) = 0 := by
        have := w.mul _ (AR a.2) _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_of_toFun_ne_zero (AR b.2) hb).2.2
        rw [div_eq_mul_inv, this]; change w.v (a : K) = 0 at ha
        rw [ha, zero_mul]
      exact (w.supp _ hu.1).1 e hu
    refine ⟨hf, div_ne_zero (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.coe_ne_zero_of_not_mem ha) hb0, ?_⟩
    rw [inv_div]; exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupLocalization.mem_localizationAt_iff hq).2 ⟨b, a, ha, rfl⟩
  obtain ⟨O', hO', hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.exists_isValuationSubalgebra_dominates (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.trivialPoint w)
  have d1 : Dominates O' w.R := hd w.R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.trivialPoint_isCentredAt_point w)
  have d2 : Dominates O' (localizationAt A q) := ⟨le1.trans d1.1, nu.trans d1.2⟩
  have e := hW.2 w.R hwW (localizationAt A q) RqW O' hO' d1 d2
  rw [e]
  exact localizationAt_le_of_forall_mem_nonUnitsIn hAO fun b hb => h0 b b.2 hb

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TubeNeighborhood
