import Foliation.AllRanks.Global.FieldCriterion.TrivialisedAffineOfLocalEquations
import Foliation.AllRanks.Global.LocalGoodness.FrameChangeAssembly
import Foliation.AllRanks.Global.KummerCharts.KummerChartAdmissibleCover
import Foliation.AllRanks.Global.KummerCharts.GaloisActionOnKummerChart
import Foliation.AllRanks.Global.KummerCharts.KummerChartFinite
import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section Inputs

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def GoodCoverOfEtaleNbhd : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Sg : Model k K) (La : DivisorList k K), IsFrameList ff Sg La →
    ∀ x : Subalgebra k K, IsClosedPointIn Sg x → ∀ (A : Subalgebra k K) (h : Fin La.length → K),
    IsTrivializedAffine Sg La A h → x ∈ spec A →
    ∀ N : InvariantIdeals.EtaleNeighborhood K Sg, N.LiesOver x → ∀ Bx : Subalgebra k E,
      InvariantIdeals.IsGoodAdmissibleCover K F N.etaleRing Bx (piGens K X π N.piece) →
      InvariantIdeals.fractionFieldIn Bx ≤ InvariantIdeals.fractionFieldIn N.etaleRing ⊔ frameKummerField ff La h →
    ∃ A₁ B₁ : Subalgebra k E, InvariantIdeals.IsEtaleOver (Statement.mapToExtension K A) A₁ ∧ IsIntegrallyClosed A₁ ∧ A₁.FG ∧
      K ≤ InvariantIdeals.fractionFieldIn A₁ ∧
      (∃ q : Ideal A₁, q.IsPrime ∧ ∀ b : K, b ∈ A → ∀ hb : (b : E) ∈ A₁, ((⟨b, hb⟩ : A₁) ∈ q ↔ b ∈ nonUnits x)) ∧
      InvariantIdeals.IsGoodAdmissibleCover K F A₁ B₁ (piGens K X π A) ∧
      InvariantIdeals.fractionFieldIn B₁ ≤ InvariantIdeals.fractionFieldIn A₁ ⊔ frameKummerField ff La h

def PiSectionNonzero : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Sg : Model k K) (La : DivisorList k K) (A : Subalgebra k K)
    (h : Fin La.length → K), IsFrameList ff Sg La → IsTrivializedAffine Sg La A h → ∃ f ∈ piGens K X π A, f ≠ 0

def GoodKummerChartDescends : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (Sg : Model k K) (La : DivisorList k K), IsFrameList ff Sg La →
    ∀ x : Subalgebra k K, IsClosedPointIn Sg x → ∀ (A : Subalgebra k K) (h : Fin La.length → K),
    IsTrivializedAffine Sg La A h → x ∈ spec A →
    ∀ C : Subalgebra k E, InvariantIdeals.IsEtaleOver (frameKummerChart ff A La h) C → InvariantIdeals.IsFoliationGood K F C (piGens K X π A) →
    (∃ Q : Ideal C, Q.IsPrime ∧ ∀ b : K, b ∈ A → ∀ hb : (b : E) ∈ C, ((⟨b, hb⟩ : C) ∈ Q ↔ b ∈ nonUnits x)) →
    ∃ f ∈ A, IsUnitIn x f ∧
      InvariantIdeals.IsFoliationGood K F (frameKummerChart ff (Desingularization.SemistableReduction.BirationalAlgebra.away A f) La h) (piGens K X π (Desingularization.SemistableReduction.BirationalAlgebra.away A f))

end Inputs

def NormalisationCommutesEtaleBaseChange (k E : Type u) [Field k] [Field E] [Algebra k E] : Prop :=
  CharZero k → ∀ (A A' C : Subalgebra k E) (P : Set E), A.FG → P ⊆ A → InvariantIdeals.IsAdmissibleCover A C P →
    InvariantIdeals.IsEtaleOver A A' → IsIntegrallyClosed A' →
    InvariantIdeals.IsEtaleOver C (InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C)) ∧
    InvariantIdeals.IsAdmissibleCover A' (InvariantIdeals.normalizationIn A' (InvariantIdeals.fractionFieldIn A' ⊔ InvariantIdeals.fractionFieldIn C)) P

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_fracE_normalizationIn (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E) (A' : Subalgebra k E)
    (hK : K ≤ InvariantIdeals.fractionFieldIn A') (L : IntermediateField k E) (hL : InvariantIdeals.fractionFieldIn A' ≤ L) :
    L ≤ InvariantIdeals.fractionFieldIn (InvariantIdeals.normalizationIn A' L) := by
  intro y hy
  have hAK : ∀ a ∈ A', a ∈ InvariantIdeals.fractionFieldIn A' := fun a ha => InvariantIdeals.mem_fractionFieldIn_of_mem A' ha
  have hfrac : ∀ z ∈ InvariantIdeals.fractionFieldIn A', ∃ a ∈ A', ∃ b ∈ A', b ≠ 0 ∧ z = a / b := by
    intro z hz
    obtain ⟨r, hr, s, hs, rfl⟩ := InvariantIdeals.exists_div_of_mem_fractionFieldIn hz
    by_cases hs0 : s = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hs0, div_zero, zero_div]⟩
    · exact ⟨r, hr, s, hs, hs0, rfl⟩
  have halgK : IsAlgebraic K y := hKE.isAlgebraic y
  letI : Algebra K (InvariantIdeals.fractionFieldIn A') := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  haveI : IsScalarTower K (InvariantIdeals.fractionFieldIn A') E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have halg : IsAlgebraic (InvariantIdeals.fractionFieldIn A') y := halgK.tower_top (InvariantIdeals.fractionFieldIn A')
  obtain ⟨d, hd, hd0, hint⟩ := KummerCharts.exists_isIntegral_mul_of_isAlgebraic (InvariantIdeals.fractionFieldIn A') A' hAK hfrac halg
  have hdL : d ∈ InvariantIdeals.normalizationIn A' L := InvariantIdeals.le_normalizationIn A' L hL hd
  have hdyL : d * y ∈ InvariantIdeals.normalizationIn A' L :=
    ⟨hint, L.mul_mem (hL (InvariantIdeals.mem_fractionFieldIn_of_mem A' hd)) hy⟩
  have : y = (d * y) / d := by field_simp
  rw [this]
  exact (InvariantIdeals.fractionFieldIn (InvariantIdeals.normalizationIn A' L)).div_mem (InvariantIdeals.mem_fractionFieldIn_of_mem _ hdyL)
    (InvariantIdeals.mem_fractionFieldIn_of_mem _ hdL)

theorem exists_prime_over_of_le_of_integral {A C : Subalgebra k E} (hAC : A ≤ C) (hint : ∀ y ∈ C, IsIntegral A y)
    (q : Ideal A) (hq : q.IsPrime) :
    ∃ Q : Ideal C, Q.IsPrime ∧ ∀ a : A, (⟨a, hAC a.2⟩ : C) ∈ Q ↔ a ∈ q := by
  letI : Algebra A C := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral A C := ⟨fun y => by
    have h1 : IsIntegral A (y : E) := hint y y.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A C E) (fun a b hab => Subtype.ext hab)).1 h1⟩
  have hker : (⊥ : Ideal C).comap (algebraMap A C) ≤ q := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have : (a : E) = 0 := congrArg Subtype.val ha
    rw [show a = 0 from Subtype.ext this]; exact zero_mem _
  haveI := hq
  obtain ⟨Q, -, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q ⊥ hker
  refine ⟨Q, hQ, fun a => ?_⟩
  rw [← hQq, Ideal.mem_comap]
  exact Iff.rfl

variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem fieldCriterionOnCharts_of_inputs (hT : GoodCoverOfEtaleNbhd K F X π) (hNEB : NormalisationCommutesEtaleBaseChange k E) (hL5 : InvariantIdeals.FinerCoverGood.{u})
    (hKD : TrivializedAffineKummerData K F X π) (hPi : PiSectionNonzero K F X π) (hD : GoodKummerChartDescends K F X π) :
    FieldCriterionOnCharts K F X π := by
  intro hS ff Sg La hL x hx A h hA hxA hN
  obtain ⟨N, hNx, Bx, hBx, hfr⟩ := hN
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : IsAlgClosed E := hS.2.2.1
  have hKE : Algebra.IsAlgebraic K E := hS.2.2.2.1
  obtain ⟨A₁, B₁, hEt, hA₁n, hA₁fg, hKA₁, ⟨q, hq, hqx⟩, hB₁, hfr₁⟩ :=
    hT hS ff Sg La hL x hx A h hA hxA N hNx Bx hBx hfr
  have hKD' := hKD hS ff Sg La A h hL hA
  have hPA : piGens K X π A ⊆ Statement.mapToExtension K A := piGens_subset K X π A
  have hadm : InvariantIdeals.IsAdmissibleCover (Statement.mapToExtension K A) (frameKummerChart ff A La h) (piGens K X π A) :=
    KummerCharts.kummerChart_isAdmissibleCover K (Statement.mapToExtension K A) (piGens K X π A) _ _ _ _ hKD' hPA
  obtain ⟨hCet, hadm₁⟩ := hNEB inferInstance (Statement.mapToExtension K A) A₁ (frameKummerChart ff A La h) (piGens K X π A) hKD'.fg hPA hadm
    hEt hA₁n
  obtain ⟨hAA₁, -⟩ := hEt
  have hP₁ : piGens K X π A ⊆ A₁ := fun y hy => hAA₁ (hPA hy)
  have hne := hPi hS ff Sg La A h hL hA

  have hKum : frameKummerField ff La h ≤ InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h) := fun y hy =>
    (KummerCharts.mem_fractionFieldIn_kummerChart_iff K (Statement.mapToExtension K A) _ _ _ _ _ hKD' y).2 hy
  have hfrle : InvariantIdeals.fractionFieldIn B₁ ≤
      InvariantIdeals.fractionFieldIn (InvariantIdeals.normalizationIn A₁ (InvariantIdeals.fractionFieldIn A₁ ⊔ InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h))) :=
    hfr₁.trans ((sup_le_sup_left hKum _).trans
      (le_fracE_normalizationIn K hKE A₁ hKA₁ _ le_sup_left))
  obtain ⟨-, -, hgood₁⟩ := hL5 k E K hKE F A₁ B₁ (piGens K X π A) hA₁fg hKA₁ hP₁ hne hB₁ _ hadm₁ hfrle

  have hle₁ : A₁ ≤ InvariantIdeals.normalizationIn A₁ (InvariantIdeals.fractionFieldIn A₁ ⊔ InvariantIdeals.fractionFieldIn (frameKummerChart ff A La h)) :=
    InvariantIdeals.le_normalizationIn A₁ _ le_sup_left
  obtain ⟨Q, hQ, hQq⟩ := exists_prime_over_of_le_of_integral hle₁ (fun y hy => InvariantIdeals.isIntegral_of_mem_normalizationIn hy) q hq
  refine hD hS ff Sg La hL x hx A h hA hxA _ hCet hgood₁.2 ⟨Q, hQ, fun b hb hbC => ?_⟩
  have hbA₁ : (b : E) ∈ A₁ := hAA₁ (Subalgebra.mem_map.2 ⟨b, hb, rfl⟩)
  have := hQq ⟨(b : E), hbA₁⟩
  rw [← hqx b hb hbA₁]
  exact this

theorem kummerChartGoodOfHenselianCover_of_inputs (hT : GoodCoverOfEtaleNbhd K F X π) (hNEB : NormalisationCommutesEtaleBaseChange k E) (hL5 : InvariantIdeals.FinerCoverGood.{u})
    (hKD : TrivializedAffineKummerData K F X π) (hPi : PiSectionNonzero K F X π) (hD : GoodKummerChartDescends K F X π) :
    KummerChartGoodOfHenselianCover K F X π :=
  kummerChartGoodOfHenselianCover_of_fieldCriterionOnCharts K F X π (fieldCriterionOnCharts_of_inputs hT hNEB hL5 hKD hPi hD)

end Foliation.AllRanks.Global.FieldCriterion
