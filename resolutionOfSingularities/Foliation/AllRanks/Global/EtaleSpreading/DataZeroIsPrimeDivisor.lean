import Foliation.AllRanks.Global.EtaleSpreading.CentreIsUnionOfDataZeros
import Foliation.AllRanks.Global.LocalGoodness.UnitsAtLocalRings
import Foliation.Curves.GlobalStep.KrullAtPoints
import Foliation.Curves.GlobalStep.SpreadingOfDeltaEquation
import Foliation.AllRanks.Local.Uniformization.NormalisationLocalisation
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.Assembly.NormalisationLocalRingsConjugate

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical IsLocalRing

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem mem_or_inv_mem_of_ringKrullDim_eq_one [Desingularization.PerfectBaseField k] {W : Model k K} (hW : IsNormalVariety W) {E₀ : Subalgebra k K}
    (hE : E₀ ∈ W) (h1 : ringKrullDim E₀ = 1) (x : K) : x ∈ E₀ ∨ x⁻¹ ∈ E₀ := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨A, hA, hEA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW hE
  haveI : IsDiscreteValuationRing E₀ := isDiscreteValuationRing_of_chart_point_dim_one hA hEA h1
  have hEpt : IsPoint E₀ := ⟨A, hA, hEA⟩
  have hEfrac : SpansFractionField E₀ := (hb.pt hEpt).2.2.1
  obtain ⟨a, ha, b, hb', hb0, hab⟩ := hEfrac x
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨a, ha⟩ : E₀) ⟨b, hb'⟩
  · right
    have hc' : a * (c : K) = b := by have := congrArg Subtype.val hc; simpa using this
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hc'; exact hb0 hc'.symm
    have e : x⁻¹ = c := by rw [hab, inv_div, ← hc']; field_simp
    rw [e]; exact c.2
  · left
    have hc' : b * (c : K) = a := by have := congrArg Subtype.val hc; simpa using this
    have e : x = c := by rw [hab, ← hc']; field_simp
    rw [e]; exact c.2

theorem height_maximal_onor_eq_one [Desingularization.PerfectBaseField k] {E₀ : Subalgebra k K} (h1 : ringKrullDim E₀ = 1) {r : ℕ}
    (n : Fin r → E) (m : ℕ) (M : Ideal (kummerNormalization K (Statement.mapToExtension K E₀) n m)) (hM : M.IsMaximal) (hM0 : M ≠ ⊥) :
    M.height = 1 := by
  have hle : Statement.mapToExtension K E₀ ≤ kummerNormalization K (Statement.mapToExtension K E₀) n m := Local.Uniformization.le_onor K _ (mem_of_mem_toE K E₀) n m
  letI : Algebra (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m) := Local.Uniformization.onor_isIntegral K _ n m hle
  have hdim : ringKrullDim (Statement.mapToExtension K E₀) = 1 := by
    rw [← h1]
    exact (ringKrullDim_eq_of_ringEquiv
      (Subalgebra.equivMapOfInjective E₀ K.val Subtype.val_injective).toRingEquiv).symm
  haveI hMc : (M.comap (algebraMap (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m))).IsPrime := Ideal.comap_isPrime _ _
  have hMh : (M.comap (algebraMap (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m))).height ≤ ((1 : ℕ) : ℕ∞) := by
    have := Ideal.height_le_ringKrullDim_of_isPrime (I := M.comap (algebraMap (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m)))
    rw [hdim] at this
    exact_mod_cast this
  have hbelow : ∀ q : Ideal (kummerNormalization K (Statement.mapToExtension K E₀) n m), q.IsPrime → q < M → q = ⊥ := by
    intro q hq hqM
    obtain ⟨x, hxM, hxq⟩ := Set.exists_of_ssubset hqM
    have hlt := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := Statement.mapToExtension K E₀) hqM.le ⟨hxM, hxq⟩
      (Algebra.IsIntegral.isIntegral x)
    haveI : (q.comap (algebraMap (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m))).IsPrime := Ideal.comap_isPrime _ _
    have hqh := (Ideal.height_le_iff.1 hMh) _ inferInstance hlt
    have hq0 : q.comap (algebraMap (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m)) = ⊥ := by
      rw [← Ideal.height_eq_zero_iff_eq_bot]
      exact ENat.lt_one_iff_eq_zero.1 (by exact_mod_cast hqh)
    exact Ideal.eq_bot_of_comap_eq_bot hq0
  have hle1 : M.height ≤ ((1 : ℕ) : ℕ∞) := by
    rw [Ideal.height_le_iff]
    intro q hq hqM
    rw [hbelow q hq hqM, Ideal.height_bot]
    exact_mod_cast zero_lt_one
  have hne0 : M.height ≠ 0 := fun h => hM0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
  exact le_antisymm (by exact_mod_cast hle1) (ENat.one_le_iff_ne_zero.2 hne0)

theorem mem_of_mem_locAt_onor_of_ringKrullDim_eq_one [Desingularization.PerfectBaseField k] {W : Model k K} (hW : IsNormalVariety W) {E₀ : Subalgebra k K}
    (hE : E₀ ∈ W) (h1 : ringKrullDim E₀ = 1) {r : ℕ} (n : Fin r → E) (m : ℕ)
    (M : Ideal (kummerNormalization K (Statement.mapToExtension K E₀) n m)) (hM : M.IsMaximal) {x : K}
    (hx : (x : E) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K E₀) n m) M) : x ∈ E₀ := by
  by_contra hxE
  have hinv : x⁻¹ ∈ E₀ := (mem_or_inv_mem_of_ringKrullDim_eq_one hW hE h1 x).resolve_left hxE
  have hpt : IsPoint E₀ := Seeing.isPoint_of_mem_isVariety hW hE
  have hle : Statement.mapToExtension K E₀ ≤ kummerNormalization K (Statement.mapToExtension K E₀) n m := Local.Uniformization.le_onor K _ (mem_of_mem_toE K E₀) n m
  letI : Algebra (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m) := Local.Uniformization.onor_isIntegral K _ n m hle
  haveI : IsLocalRing (Statement.mapToExtension K E₀) := (Local.Assembly.toE_localNoetherianNormal_of_isPoint K E₀ hpt).1
  have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := Statement.mapToExtension K E₀) M
  have he := IsLocalRing.eq_maximalIdeal hmax
  have hyE : ((x⁻¹ : K) : E) ∈ Statement.mapToExtension K E₀ := Subalgebra.mem_map.mpr ⟨x⁻¹, hinv, rfl⟩
  have hy : (⟨_, hyE⟩ : Statement.mapToExtension K E₀) ∈ maximalIdeal (Statement.mapToExtension K E₀) := by
    refine (IsLocalRing.mem_maximalIdeal _).2 (fun hu => ?_)
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.1 hu
    have hz' : ((x⁻¹ : K) : E) * (z : E) = 1 := by have := congrArg Subtype.val hz; simpa using this
    have hzx : (z : E) = (x : E) := by
      rw [eq_inv_of_mul_eq_one_right hz', IntermediateField.coe_inv, inv_inv]
    obtain ⟨w, hw, hwz⟩ := Subalgebra.mem_map.mp z.2
    apply hxE
    have : w = x := Subtype.ext (by rw [← hzx, ← hwz]; rfl)
    exact this ▸ hw
  rw [← he] at hy
  have hy' : algebraMap (Statement.mapToExtension K E₀) (kummerNormalization K (Statement.mapToExtension K E₀) n m) ⟨_, hyE⟩ ∈ M := hy
  obtain ⟨a, b, hb, hab⟩ := (Local.Slicing.mem_localizationAt_iff (kummerNormalization K (Statement.mapToExtension K E₀) n m) M hM.isPrime (x : E)).1 hx
  apply hb
  have hb0 : (b : E) ≠ 0 := by
    intro h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]; exact M.zero_mem
  have hx0 : (x : E) ≠ 0 := by
    intro h0; rw [h0] at hab
    have : (a : E) = 0 := by
      have h2 := congrArg (fun t => t * (b : E)) hab
      simp only [zero_mul] at h2
      rw [div_mul_cancel₀ _ hb0] at h2
      exact h2.symm
    exact hxE (by rw [show x = 0 from by exact_mod_cast h0]; exact zero_mem _)
  have hmul := M.mul_mem_right a hy'
  convert hmul using 1
  apply Subtype.ext
  show (b : E) = ((x⁻¹ : K) : E) * (a : E)
  have ha0 : (a : E) ≠ 0 := by intro h; rw [h, zero_div] at hab; exact hx0 hab
  rw [IntermediateField.coe_inv, hab, inv_div, div_mul_cancel₀ _ ha0]

variable (K F X π)

theorem dataZero_eq_primeDivisor (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (V : Model k K) (hV : IsAdaptedNbhd P V)
    (i : Fin P.numEquations) :
    ∃ Pi ∈ V, ringKrullDim Pi = 1 ∧ P.point ≤ Pi ∧ ∀ R ∈ V, (P.equations i ∈ nonUnits R ↔ R ≤ Pi) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hGR : ∀ R ∈ V, P.equations i ∈ R := (centre_eq_iUnion_dataZeros hS P V hV).2 i
  have hpt : ∀ R ∈ V, IsPoint R := fun R hR => Seeing.isPoint_of_mem_isVariety P.isNormalVariety (hV.1.1 hR)
  have hGn : ((P.equations i : K) : E) = P.roots i ^ P.rootDegree := (P.isStronglyVeryGood_roots.1.1.2.2.1 i).symm
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hn0 := vgPoint_root_ne_zero P i
  have hG0 : P.equations i ≠ 0 := by
    intro h0
    apply hn0
    have : P.roots i ^ P.rootDegree = 0 := by rw [← hGn, h0]; simp
    exact (pow_eq_zero_iff hm.ne').mp this

  have hGy : P.equations i ∈ nonUnits P.point := by
    refine ⟨hGR P.point hV.2.1, fun hu => ?_⟩
    obtain ⟨⟨hwd, -⟩, -⟩ := P.isStronglyVeryGood_roots
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree)
    obtain ⟨hreg, nb, hnb, e, nl, hspan, -⟩ := hwd.2.2.2 M hM
    haveI := hreg
    have hGinv : (((P.equations i)⁻¹ : K) : E) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree) M :=
      le_locAt_maximal _ hM (Local.Uniformization.le_onor K _ (mem_of_mem_toE K P.point) _ _ (Subalgebra.mem_map.mpr ⟨_, hu.2.2, rfl⟩))
    have hmem : nb i ∈ maximalIdeal (Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K P.point) P.roots P.rootDegree) M) := by
      rw [← hspan]; exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    apply (IsLocalRing.mem_maximalIdeal _).mp hmem
    have h1 : nb i ^ P.rootDegree * ⟨_, hGinv⟩ = 1 := by
      apply Subtype.ext
      have hGE : ((P.equations i : K) : E) ≠ 0 := fun h => hG0 (Subtype.ext h)
      simp only [SubmonoidClass.coe_pow, Subalgebra.coe_mul, OneMemClass.coe_one, hnb]
      rw [IntermediateField.coe_inv, ← hGn]
      exact mul_inv_cancel₀ hGE
    exact (isUnit_pow_iff hm.ne').mp (isUnit_iff_exists_inv.2 ⟨_, h1⟩)

  have hexE : ∀ R ∈ V, P.equations i ∈ nonUnits R → ∃ E' ∈ V, ringKrullDim E' = 1 ∧ R ≤ E' ∧ P.equations i ∈ nonUnits E' := by
    intro R hR hnu
    have hnot : (P.equations i)⁻¹ ∉ R := fun h => hnu.2 ⟨hnu.1, hG0, h⟩
    by_contra hno
    apply hnot
    refine memOfNonnegAtPrimeDivisors k K P.model P.isNormalVariety R (hV.1.1 hR) (P.equations i)⁻¹ (fun E' hE' hRE' ν hν => ?_)
    by_contra hneg
    apply hno
    obtain ⟨A, -, hRA, hAV⟩ := hV.1.2 R hR
    have hAR : A ≤ R := by
      obtain ⟨p, -, rfl⟩ := hRA
      exact fun a ha => Algebra.subset_adjoin (Or.inl ha)
    have hE'A : E' ∈ spec A :=
      (ChartProperties.normalVarietyProperties k).chart_mem P.isNormalVariety (fun x hx => hV.1.1 (hAV hx)) hE'.1 (le_trans hAR hRE')
    have hE'V : E' ∈ V := hAV hE'A
    refine ⟨E', hE'V, hE'.2, hRE', hGR E' hE'V, fun hu => hneg ?_⟩
    have : (P.equations i)⁻¹ ∈ ({f : K | 0 ≤ ν f} : Set K) := by rw [hν.1]; exact hu.2.2
    exact this

  have hexM : ∀ R ∈ V, P.equations i ∈ nonUnits R → ∃ M : Ideal (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree), M.IsMaximal ∧
      (P.roots i)⁻¹ ∉ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) M ∧ M ≠ ⊥ := by
    intro R hR hnu
    by_contra hno
    push_neg at hno
    have hinv : (P.roots i)⁻¹ ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := by
      refine mem_of_forall_maximal_mem_localisation _ (fun M hM => ?_)
      by_contra h
      by_cases hb : M = ⊥
      · have hnM : (⟨P.roots i, hV.2.2.1 R hR i⟩ : kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree) ∉ M := by
          rw [hb, Ideal.mem_bot]; intro h0; exact hn0 (congrArg Subtype.val h0)
        exact h ((Local.Slicing.mem_localizationAt_iff _ M hM.isPrime _).2 ⟨1, _, hnM, by simp⟩)
      · exact hb (hno M hM h)
    have hGiO : (((P.equations i)⁻¹ : K) : E) ∈ kummerNormalization K (Statement.mapToExtension K R) P.roots P.rootDegree := by
      rw [IntermediateField.coe_inv, hGn, ← inv_pow]; exact Subalgebra.pow_mem _ hinv _
    exact hnu.2 ⟨hnu.1, hG0, mem_of_isIntegral_toE (hpt R hR) hGiO.1⟩

  have huniq : ∀ E₁ ∈ V, ∀ E₂ ∈ V, ringKrullDim E₁ = 1 → ringKrullDim E₂ = 1 → P.equations i ∈ nonUnits E₁ →
      P.equations i ∈ nonUnits E₂ → E₁ = E₂ := by
    intro E₁ h1V E₂ h2V h11 h21 hn1 hn2
    obtain ⟨M₁, hM₁, hnM₁, hb₁⟩ := hexM E₁ h1V hn1
    obtain ⟨M₂, hM₂, hnM₂, hb₂⟩ := hexM E₂ h2V hn2
    obtain ⟨σ, hσ⟩ := hV.2.2.2.2.2 i E₁ h1V E₂ h2V M₁ M₂ hM₁.isPrime hM₂.isPrime
      (height_maximal_onor_eq_one h11 P.roots P.rootDegree M₁ hM₁ hb₁) (height_maximal_onor_eq_one h21 P.roots P.rootDegree M₂ hM₂ hb₂) hnM₁ hnM₂
    have hle : E₁ ≤ E₂ := by
      intro x hx
      have hxL : (x : E) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K E₁) P.roots P.rootDegree) M₁ :=
        le_locAt_maximal _ hM₁ (Local.Uniformization.le_onor K _ (mem_of_mem_toE K E₁) _ _ (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
      have hxL2 : (x : E) ∈ Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K E₂) P.roots P.rootDegree) M₂ := by
        rw [← hσ]
        refine Subalgebra.mem_map.mpr ⟨_, hxL, ?_⟩
        rw [AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
        exact σ.commutes x
      exact mem_of_mem_locAt_onor_of_ringKrullDim_eq_one P.isNormalVariety (hV.1.1 h2V) h21 P.roots P.rootDegree M₂ hM₂ hxL2
    exact eq_of_le_of_ringKrullDim_eq_one P.isNormalVariety (hV.1.1 h1V) (hV.1.1 h2V) hle h11 h21
  obtain ⟨Pi, hPiV, hPi1, hyPi, hGPi⟩ := hexE P.point hV.2.1 hGy
  refine ⟨Pi, hPiV, hPi1, hyPi, fun R hR => ⟨fun hnu => ?_, fun hle => ?_⟩⟩
  · obtain ⟨E', hE'V, hE'1, hRE', hGE'⟩ := hexE R hR hnu
    rw [← huniq E' hE'V Pi hPiV hE'1 hPi1 hGE' hGPi]
    exact hRE'
  · exact ⟨hGR R hR, fun hu => hGPi.2 ⟨hle hu.1, hu.2.1, hle hu.2.2⟩⟩

theorem adaptedNeighbourhood_centreStructure : AdaptedNbhdBoundaryDecomposition K F X π := fun hS P V hV =>
  ⟨(centre_eq_iUnion_dataZeros hS P V hV).1, fun i => ⟨(centre_eq_iUnion_dataZeros hS P V hV).2 i, dataZero_eq_primeDivisor K F X π hS P V hV i⟩⟩

end Foliation.AllRanks.Global.EtaleSpreading
