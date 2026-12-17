import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentConductor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CenterDomination
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isIntegral_of_mem_normalization {C : Subalgebra k K} {x : K} (hx : x ∈ normalization C) : IsIntegral C x := by
  have : normalization C ≤ (integralClosure C K).restrictScalars k := Algebra.adjoin_le (fun y hy => hy)
  exact this hx

theorem mem_normalization_of_isIntegral {C : Subalgebra k K} {x : K} (hx : IsIntegral C x) : x ∈ normalization C :=
  Algebra.subset_adjoin hx

theorem le_normalization (C : Subalgebra k K) : C ≤ normalization C := fun x hx =>
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization.mem_normalization_of_isIntegral (isIntegral_algebraMap (R := C) (x := ⟨x, hx⟩))

theorem normalization_mono {C D : Subalgebra k K} (h : C ≤ D) : normalization C ≤ normalization D := by
  apply Algebra.adjoin_le
  rintro x ⟨p, hm, hp⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization.mem_normalization_of_isIntegral ⟨p.map (Subalgebra.inclusion h).toRingHom, hm.map _, ?_⟩
  rw [Polynomial.eval₂_map]; exact hp


theorem exists_mul_isIntegral_of_isIntegral_localizationAt {B : Subalgebra k K} {q : Ideal B} (hq : q.IsPrime) {x : K} (hx : IsIntegral (localizationAt B q) x) :
    ∃ m : B, m ∉ q ∧ IsIntegral B ((m : K) * x) := by
  letI : Algebra B (localizationAt B q) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.le_localizationAt B q)).toRingHom.toAlgebra
  haveI : IsScalarTower B (localizationAt B q) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization q.primeCompl (localizationAt B q) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.mem_localizationAt_iff hq).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.coe_ne_zero_of_notMem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization q.primeCompl x hx
  exact ⟨m, m.2, hm⟩


theorem mem_conductor_localizationAt {B : Subalgebra k K} {q : Ideal B} (hq : q.IsPrime) {x : K} (hx : x ∈ conductor B) :
    x ∈ conductor (localizationAt B q) := by
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.le_localizationAt B q hx.1, fun y hy => ?_⟩
  obtain ⟨m, hm, hmi⟩ := exists_mul_isIntegral_of_isIntegral_localizationAt hq (isIntegral_of_mem_normalization hy)
  have h1 : x * ((m : K) * y) ∈ B := hx.2 _ (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization.mem_normalization_of_isIntegral hmi)
  refine (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.mem_localizationAt_iff hq).2 ⟨⟨_, h1⟩, m, hm, ?_⟩
  show x * y = x * ((m : K) * y) / (m : K)
  field_simp [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.coe_ne_zero_of_notMem hm]

theorem mem_conductor_of_mul_mem {B : Subalgebra k K} {T : Set K} (hT : (normalization B : Set K) = spanIn B T) {z : K}
    (hz : z ∈ B) (hzT : ∀ t ∈ T, z * t ∈ B) : z ∈ conductor B := by
  refine ⟨hz, fun y hy => ?_⟩
  have hy' : y ∈ spanIn B T := by rw [← hT]; exact hy
  change y ∈ Submodule.span B T at hy'
  clear hy
  induction hy' using Submodule.span_induction with
  | mem t ht => exact hzT t ht
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact B.add_mem ha hb
  | smul c a _ ha =>
    rw [Algebra.smul_def]
    have : z * ((algebraMap B K c) * a) = (c : K) * (z * a) := by
      rw [show (algebraMap B K c) = (c : K) from rfl]; ring
    rw [this]; exact B.mul_mem c.2 ha

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]


theorem exists_mul_mem_conductor_of_mem_conductor_localizationAt {B : Subalgebra k K} {T : Set K} (hT : (normalization B : Set K) = spanIn B T) (hTf : T.Finite)
    {q : Ideal B} (hq : q.IsPrime) {x : K} (hx : x ∈ conductor (localizationAt B q)) :
    ∃ m : B, m ∉ q ∧ (m : K) * x ∈ conductor B := by
  have hxt : ∀ t ∈ T, x * t ∈ localizationAt B q := fun t ht => hx.2 t (normalization_mono (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.le_localizationAt B q)
    (by have : t ∈ (normalization B : Set K) := by rw [hT]; exact Submodule.subset_span ht
        exact this))
  have key : ∀ s : Finset K, (↑s ⊆ T) → ∃ m : B, m ∉ q ∧ (m : K) * x ∈ B ∧ ∀ t ∈ s, (m : K) * x * t ∈ B := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.mem_localizationAt_iff hq).1 hx.1
      refine ⟨b, hb, ?_, by simp⟩
      rw [e, mul_div_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.coe_ne_zero_of_notMem hb)]; exact a.2
    | insert t s hts ih =>
      intro hs
      obtain ⟨m, hm, hmx, hms⟩ := ih (fun y hy => hs (Finset.mem_insert_of_mem hy))
      obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.mem_localizationAt_iff hq).1 (hxt t (hs (Finset.mem_insert_self t s)))
      refine ⟨m * b, fun h => (hq.mem_or_mem h).elim hm hb, ?_, ?_⟩
      · have : ((m * b : B) : K) * x = (b : K) * ((m : K) * x) := by push_cast; ring
        rw [this]; exact B.mul_mem b.2 hmx
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · have : ((m * b : B) : K) * x * y = (m : K) * (a : K) := by
            push_cast
            rw [show (a : K) = x * y * b by rw [e, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.coe_ne_zero_of_notMem hb)]]; ring
          rw [this]; exact B.mul_mem m.2 a.2
        · have : ((m * b : B) : K) * x * y = (b : K) * ((m : K) * x * y) := by push_cast; ring
          rw [this]; exact B.mul_mem b.2 (hms y hy)
  obtain ⟨m, hm, hmx, hms⟩ := key hTf.toFinset (by simp)
  exact ⟨m, hm, mem_conductor_of_mul_mem hT hmx (fun t ht => by
    have := hms t (hTf.mem_toFinset.2 ht); simpa [mul_assoc] using this)⟩

theorem exists_ne_zero_mem_conductor {B : Subalgebra k K} {T : Set K} (hT : (normalization B : Set K) = spanIn B T) (hTf : T.Finite)
    (hF : ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) : ∃ z ∈ conductor B, z ≠ 0 := by
  have key : ∀ s : Finset K, ∃ m : K, m ∈ B ∧ m ≠ 0 ∧ ∀ t ∈ s, m * t ∈ B := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨1, B.one_mem, one_ne_zero, by simp⟩
    | insert t s hts ih =>
      obtain ⟨m, hm, hm0, hms⟩ := ih
      obtain ⟨a, ha, b, hb, hb0, e⟩ := hF t
      refine ⟨m * b, B.mul_mem hm hb, mul_ne_zero hm0 hb0, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · have : m * b * y = m * a := by rw [e]; field_simp
        rw [this]; exact B.mul_mem hm ha
      · have : m * b * y = b * (m * y) := by ring
        rw [this]; exact B.mul_mem hb (hms y hy)
  obtain ⟨m, hm, hm0, hms⟩ := key hTf.toFinset
  exact ⟨m, mem_conductor_of_mul_mem hT hm (fun t ht => hms t (hTf.mem_toFinset.2 ht)), hm0⟩

theorem one_mem_conductor_of_isRegularLocalRing (T : Subalgebra k K) [IsRegularLocalRing T]
    (hF : ∀ x : K, ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b) : (1 : K) ∈ conductor T := by
  haveI : IsIntegrallyClosed T := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing T
  haveI : IsFractionRing T K := IsFractionRing.of_field (R := T) (K := K) fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨T.one_mem, fun y hy => ?_⟩
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := T) (K := K)).1 (isIntegral_of_mem_normalization hy)
  rw [one_mul, ← hz]; exact z.2

theorem mem_piece_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  have hsup : ∀ y ∈ ⨆ l, G.pc l, y ∈ G.pc 0 := by
    intro y hy
    have e : (⨆ l, G.pc l) = G.pc 0 := by
      rw [iSup_unique]; congr 1; exact Subsingleton.elim _ _
    rwa [e] at hy
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have h1 := G.inv 0 b (hsup b hb)
  have h2 := G.mul 0 (-0) a b⁻¹ (hsup a ha) h1
  simpa [div_eq_mul_inv] using h2

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization
