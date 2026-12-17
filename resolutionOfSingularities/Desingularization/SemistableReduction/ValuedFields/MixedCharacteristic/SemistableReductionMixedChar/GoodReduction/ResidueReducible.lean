import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Retractions.Expansion
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.Defs
open IntermediateField KaehlerDifferential
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction

theorem semistableReductionMixedCharForAll_of_allResidueReducible : SemistableReductionMixedCharForAll.{u} → ReductionSteps.AllResidueReducible.{u} := by
  intro hSemistableReductionMixedChar p _ k _ _ Ω _ _ _ w hc hG hp l C d hd a δ ha hpδ hδ
  classical
  obtain ⟨hTf, -, hApproxByUniformizer⟩ := hSemistableReductionMixedChar p k Ω w hc hG hp l
  have : IsAlgClosed k := hG.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
  obtain ⟨-, -, hdl, -, hexp⟩ := ((ValuationCharts.ChartConstruction.dual (k := k) (Ω := Ω) (w := w) hG) l C).2 d hd
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_contra hcon
  push Not at hcon
  obtain ⟨B, ⟨-, hB1, hBl⟩, hRB⟩ := C.aff
  have hBsub : ∀ g ∈ B, g ∈ l := fun g hg => (hBl g).2 ⟨g, hg, 1, B.one_mem, by simp⟩
  have hRc : ∀ f ∈ C.R, f ∈ valuationCenter w B := fun f hf => by
    rw [← SetLike.mem_coe, hRB] at hf; exact hf
  have hRl : ∀ f ∈ C.R, f ∈ l := fun f hf => by
    obtain ⟨g, hg, h, hh, _, rfl⟩ := hRc f hf
    exact div_mem (hBsub g hg) (hBsub h hh)
  have hR1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => by
    obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hRc f hf
    rw [map_div₀, hh1, div_one]; exact hB1 g hg
  have ht : ∀ i, C.parameter i ∈ C.R := by
    rintro (i | i | i)
    · exact (C.x_mem i).1
    · exact (C.y_mem i).1
    · exact C.W_mem i
  have hx0 : ∀ i, C.x i ≠ 0 := fun i hi => by
    have h := C.prod_eq
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero] at h
    exact C.pi_ne ((algebraMap k Ω).injective (by rw [← h, map_zero]))
  have hν0 : ∀ i, C.valuation i ≠ 0 := by
    rintro (i | i)
    · exact hx0 i
    · exact one_ne_zero
  have hνl : ∀ i, C.valuation i ∈ l := by
    rintro (i | i)
    · exact hRl _ (C.x_mem i).1
    · exact l.one_mem
  have hp0 : 0 < w (p : Ω) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hδ0 : 0 < δ := hp0.trans hpδ
  have hm : Finset.univ.sup (fun i => w (d i a)) < δ := (Finset.sup_lt_iff hδ0).2 fun i _ => hcon i
  obtain ⟨π, -, hπ1, hπ2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG (a := max (Finset.univ.sup (fun i => w (d i a))) (w (p : Ω))) (b := δ)
    (lt_max_of_lt_right hp0) (max_lt hm hpδ)
  have hdπ : ∀ i, w (d i a) < w (algebraMap k Ω π) := fun i =>
    ((Finset.le_sup (f := fun i => w (d i a)) (Finset.mem_univ i)).trans (le_max_left _ _)).trans_lt hπ1
  have hpπ : w (p : Ω) < w (algebraMap k Ω π) := (le_max_right _ _).trans_lt hπ1
  have hπpos : 0 < w (algebraMap k Ω π) := hp0.trans hpπ
  have hπ0 : algebraMap k Ω π ≠ 0 := (Valuation.ne_zero_iff w).1 hπpos.ne'
  have hδ1 : δ ≤ 1 := by
    have := hδ 0 l.zero_mem
    rw [zero_pow (Fact.out : p.Prime).ne_zero, sub_zero] at this
    exact this.trans ha
  have hπlt : w (algebraMap k Ω π) < 1 := hπ2.trans_le hδ1
  have hγ : ∀ i, ∃ γ : k, γ ≠ 0 ∧ w (algebraMap k Ω γ * C.parameter i) ≤ 1 ∧
      w (d i a) ≤ w (algebraMap k Ω π) * w (algebraMap k Ω γ * C.valuation i) := by
    rintro (i | i)
    · have hxpos : 0 < w (C.x i) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hx0 i))
      have hη : w (d (Sum.inl i) a) / w (algebraMap k Ω π) < 1 := (div_lt_one hπpos).2 (hdπ _)
      obtain ⟨η, hη1, hη2⟩ := exists_between hη
      have hηpos : 0 < η := lt_of_le_of_lt zero_le hη1
      obtain ⟨γ, -, hγ1, hγ2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG (a := η / w (C.x i)) (b := 1 / w (C.x i)) (div_pos hηpos hxpos)
        (div_lt_div_of_pos_right hη2 hxpos)
      have h1 : η < w (algebraMap k Ω γ) * w (C.x i) := (div_lt_iff₀ hxpos).1 hγ1
      have h2 : w (algebraMap k Ω γ) * w (C.x i) < 1 := (lt_div_iff₀ hxpos).1 hγ2
      refine ⟨γ, ?_, ?_, ?_⟩
      · rintro rfl
        rw [map_zero, map_zero, zero_mul] at h1
        exact absurd h1 (not_lt.2 zero_le)
      · rw [map_mul]; exact h2.le
      · rw [map_mul]
        change _ ≤ _ * (_ * w (C.x i))
        have h3 : w (d (Sum.inl i) a) < η * w (algebraMap k Ω π) := (div_lt_iff₀ hπpos).1 hη1
        calc w (d (Sum.inl i) a) ≤ η * w (algebraMap k Ω π) := h3.le
          _ ≤ (w (algebraMap k Ω γ) * w (C.x i)) * w (algebraMap k Ω π) := by gcongr
          _ = _ := mul_comm _ _
    · refine ⟨1, one_ne_zero, ?_, ?_⟩
      · rw [map_one, one_mul]; exact hR1 _ (ht _)
      · change _ ≤ _ * w (_ * 1)
        rw [map_one, one_mul, map_one, mul_one]; exact (hdπ _).le
  choose γ hγ0 hγ1 hγ2 using hγ
  let _ := FormalSmoothness.integralAlgebra (w.comap (algebraMap k Ω)) (restrict w l) (fun _ => rfl)
  have : IsScalarTower (w.comap (algebraMap k Ω)).integer (restrict w l).integer l := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hO := Valuation.integer.integers (w.comap (algebraMap k Ω))
  let τ : C.Index → l := fun i => ⟨C.parameter i, hRl _ (ht i)⟩
  let c : C.Index → l := fun i => ⟨d i a / C.valuation i, div_mem (hdl i a) (hνl i)⟩
  have hE := expand_eq hO l τ c a (fun D => by
    rw [hexp D τ (fun _ => rfl) a]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = D (τ i) * (d i a / C.valuation i)
    ring)
  let t' : C.Index → (restrict w l).integer := fun i => ⟨algebraMap k l (γ i) * τ i, hγ1 i⟩
  have hγΩ : ∀ i, algebraMap k Ω (γ i) ≠ 0 := fun i h => hγ0 i ((algebraMap k Ω).injective (by rw [h, map_zero]))
  let e : C.Index → (restrict w l).integer := fun i =>
    ⟨⟨d i a / (algebraMap k Ω π * (algebraMap k Ω (γ i) * C.valuation i)),
      div_mem (hdl i a) (mul_mem (l.algebraMap_mem π) (mul_mem (l.algebraMap_mem (γ i)) (hνl i)))⟩, by
      change w (d i a / (algebraMap k Ω π * (algebraMap k Ω (γ i) * C.valuation i))) ≤ 1
      have hpos : 0 < w (algebraMap k Ω π * (algebraMap k Ω (γ i) * C.valuation i)) :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hπ0 (mul_ne_zero (hγΩ i) (hν0 i))))
      rw [map_div₀, div_le_one hpos, map_mul]
      exact hγ2 i⟩
  have hω := descends (O := (w.comap (algebraMap k Ω)).integer) (V := (restrict w l).integer) (L := l)
    (Valuation.integer.integers _) hTf ⟨π, hπlt.le⟩ ⟨a, ha⟩ e t' (by
      change D _ l a = _
      rw [hE]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = _ • D _ l (algebraMap k l (γ i) * τ i)
      rw [Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Retraction.map_smul hO, smul_smul]
      congr 1
      apply Subtype.ext
      change d i a / C.valuation i = algebraMap k Ω π * (d i a / (algebraMap k Ω π * (algebraMap k Ω (γ i) * C.valuation i))) * algebraMap k Ω (γ i)
      have := hγΩ i
      have := hν0 i
      field_simp)
  obtain ⟨h, b, hb⟩ := hApproxByUniformizer ⟨π, hπlt.le⟩ (by rw [Valuation.comap_apply, map_natCast]; exact hpπ.le) hπlt ⟨a, ha⟩
    ⟨_, by rw [hω, algebraMap_smul]⟩
  have h4 : (a : Ω) - ((h : l) : Ω) ^ p = algebraMap k Ω π * ((b : l) : Ω) :=
    congrArg (fun z : (restrict w l).integer => ((z : l) : Ω)) hb
  have h5 := hδ ((h : l) : Ω) (h : l).2
  rw [h4, map_mul] at h5
  exact absurd (h5.trans (mul_le_of_le_one_right' b.2)) (not_le.2 hπ2)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
