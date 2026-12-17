import Desingularization.MathlibCompat.RingHom
import Foliation.CodimOne.CurvesInputs.ResidueFieldTranscendenceDegree
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.SettingBasicLemmas
import Foliation.CodimOne.CurvesInputs.ChartRingMembership
import Foliation.CodimOne.CurvesInputs.ChartRingEvaluationKernel
import Foliation.CodimOne.CurvesInputs.ChartRingLocalIndEtale
import Foliation.CodimOne.CurvesInputs.EvaluationImageHenselian
import Foliation.CodimOne.CurvesInputs.EssentiallyEtaleKappaPrimeLocalization
import Foliation.CodimOne.CurvesInputs.KappaPrimeChartLocalization
import Foliation.CodimOne.CurvesInputs.RegularLocalChartLocalization
import Foliation.CodimOne.CurvesInputs.ChartVariablesPolynomialAlgebra
import Foliation.CodimOne.CurvesInputs.LiftedRationalFunctionField
import Foliation.CodimOne.CurvesInputs.LiftedChartCoordinates
import Foliation.CodimOne.CurvesInputs.LiftedCenterConjugates
import Foliation.CodimOne.CurvesInputs.LiftedMonomialsInSetting
import Foliation.CodimOne.CurvesInputs.LocalizationAtEvaluationKernel
import Foliation.CodimOne.CurvesInputs.EvaluationKernelPrimeAndSurjective
import Foliation.CodimOne.CurvesInputs.HenselianRingGeneratedByOmega
import Foliation.CodimOne.CurvesInputs.MonomialsAndValuationRingAdjoinOmega
import Foliation.CodimOne.CurvesInputs.HenselianHullInStrictHenselization
import Foliation.CodimOne.CurvesInputs.NormBallHenselian
import Foliation.CodimOne.CurvesInputs.ParametersAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.EvSurjectiveOnFTa
import Foliation.CodimOne.CurvesInputs.EvAndResElementary
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.CodimOne.CurvesInputs.ChartRingIsHenselization
import Foliation.CodimOne.CurvesInputs.AMIsHenselization
import Foliation.CodimOne.CurvesInputs.PolynomialsOverValuationRingNormal
import Foliation.CodimOne.CurvesInputs.HenselianHullIsHenselization
import Foliation.CodimOne.CurvesInputs.LocalizationAtNormBallIdeal
import Foliation.CodimOne.CurvesInputs.HenselizedChartRingInAM
import Foliation.CodimOne.CurvesInputs.HenselizationStatementsAssembly
import Foliation.CodimOne.CurvesInputs.HenselizationLocalIndEtale
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase StrictHenselianSetting IsLocalRing Cardinal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem _root_.Foliation.CodimOne.CurvesInputs.one_notMem_centrePrime_of_isStdRg (hS : S.IsStandardRings) : (1 : S.affineRing) ∉ S.centrePrime := (Ideal.ne_top_iff_one _).1 hS.centrePrime_isPrime.ne_top

theorem _root_.Foliation.CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg (hS : S.IsStandardRings) {a : E} (ha : a ∈ S.affineRing) : a ∈ S.localRing := by
  have : a ∈ (S.localRing : Set E) := by
    rw [hS.localRing_eq]; exact ⟨⟨a, ha⟩, 1, CodimOne.CurvesInputs.one_notMem_centrePrime_of_isStdRg hS, by simp⟩
  exact this

theorem _root_.Foliation.CodimOne.CurvesInputs.coe_ne_zero_of_notMem_centrePrime {b : S.affineRing} (hb : b ∉ S.centrePrime) : (b : E) ≠ 0 := by
  intro h; apply hb
  have : b = 0 := Subtype.ext h
  rw [this]; exact S.centrePrime.zero_mem

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.residueRingHomOfA (hS : S.IsStandardRings) : S.affineRing →+* S.residueField where
  toFun a := ⟨S.residueMap a, hS.residueMap_mem _ (CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS a.2)⟩
  map_one' := Subtype.ext (by show S.residueMap 1 = 1; simpa using hS.residueMap_algebraMap 1)
  map_mul' a b := Subtype.ext (hS.residueMap_mul _ (CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS a.2) _ (CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS b.2))
  map_zero' := Subtype.ext (by show S.residueMap 0 = 0; simpa using hS.residueMap_algebraMap 0)
  map_add' a b := Subtype.ext (hS.residueMap_add _ (CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS a.2) _ (CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS b.2))

theorem _root_.Foliation.CodimOne.CurvesInputs.inv_mem_O_of_notMem_centrePrime_of_isStdRg (hS : S.IsStandardRings) {b : S.affineRing} (hb : b ∉ S.centrePrime) : (b : E)⁻¹ ∈ S.localRing := by
  have : (b : E)⁻¹ ∈ (S.localRing : Set E) := by
    rw [hS.localRing_eq]; exact ⟨1, b, hb, by simp⟩
  exact this

theorem _root_.Foliation.CodimOne.CurvesInputs.residueRingHomOfA_eq_zero_iff_mem_centrePrime_of_isStdRg (hS : S.IsStandardRings) (a : S.affineRing) : CodimOne.CurvesInputs.residueRingHomOfA hS a = 0 ↔ a ∈ S.centrePrime := by
  have hres0 := hS.residueMap_eq_zero_iff (a : E) (CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS a.2)
  constructor
  · intro h
    have h' : S.residueMap (a : E) = 0 := congrArg Subtype.val h
    rcases hres0.1 h' with h0 | hinv
    · have : a = 0 := Subtype.ext h0
      rw [this]; exact S.centrePrime.zero_mem
    · by_contra hnot
      exact hinv (CodimOne.CurvesInputs.inv_mem_O_of_notMem_centrePrime_of_isStdRg hS hnot)
  · intro ha
    apply Subtype.ext
    show S.residueMap (a : E) = 0
    apply hres0.2
    by_cases h0 : (a : E) = 0
    · exact Or.inl h0
    right
    intro hinv
    have hinv' : (a : E)⁻¹ ∈ (S.localRing : Set E) := hinv
    rw [hS.localRing_eq] at hinv'
    obtain ⟨a', b', hb', he⟩ := hinv'
    have hb0 := CodimOne.CurvesInputs.coe_ne_zero_of_notMem_centrePrime hb'
    have h2 : (a' : E) = (a : E)⁻¹ * b' := by rw [he, div_mul_cancel₀ _ hb0]
    have h3 : (b' : E) = (a : E) * a' := by rw [h2, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    apply hb'
    have : b' = a * a' := Subtype.ext h3
    rw [this]; exact S.centrePrime.mul_mem_right _ ha

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.residueRingHomOfQuotient (hS : S.IsStandardRings) : S.affineRing ⧸ S.centrePrime →+* S.residueField :=
  Ideal.Quotient.lift S.centrePrime (CodimOne.CurvesInputs.residueRingHomOfA hS) (fun a ha => (CodimOne.CurvesInputs.residueRingHomOfA_eq_zero_iff_mem_centrePrime_of_isStdRg hS a).2 ha)

theorem _root_.Foliation.CodimOne.CurvesInputs.residueRingHomOfQuotient_injective_of_isStdRg (hS : S.IsStandardRings) : Function.Injective (CodimOne.CurvesInputs.residueRingHomOfQuotient hS) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [CodimOne.CurvesInputs.residueRingHomOfQuotient, Ideal.Quotient.lift_mk] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.2 ((CodimOne.CurvesInputs.residueRingHomOfA_eq_zero_iff_mem_centrePrime_of_isStdRg hS a).1 hx)

theorem _root_.Foliation.CodimOne.CurvesInputs.isFractionRing_quotient_centrePrime_residueField_of_isStdRg (hS : S.IsStandardRings) :
    letI := (CodimOne.CurvesInputs.residueRingHomOfQuotient hS).toAlgebra
    IsFractionRing (S.affineRing ⧸ S.centrePrime) S.residueField := by
  letI := (CodimOne.CurvesInputs.residueRingHomOfQuotient hS).toAlgebra
  haveI : FaithfulSMul (S.affineRing ⧸ S.centrePrime) S.residueField := (faithfulSMul_iff_algebraMap_injective _ _).2 (CodimOne.CurvesInputs.residueRingHomOfQuotient_injective_of_isStdRg hS)
  refine IsFractionRing.of_field _ _ (fun z => ?_)
  obtain ⟨h, hO, hz⟩ := hS.residueMap_surj z z.2
  have hO' : h ∈ (S.localRing : Set E) := hO
  rw [hS.localRing_eq] at hO'
  obtain ⟨a, b, hb, rfl⟩ := hO'
  refine ⟨Ideal.Quotient.mk S.centrePrime a, Ideal.Quotient.mk S.centrePrime b, ?_⟩
  have hb0 := CodimOne.CurvesInputs.coe_ne_zero_of_notMem_centrePrime hb
  have hrb : CodimOne.CurvesInputs.residueRingHomOfA hS b ≠ 0 := fun h => hb ((CodimOne.CurvesInputs.residueRingHomOfA_eq_zero_iff_mem_centrePrime_of_isStdRg hS b).1 h)
  have hab : (a : E) / b * b = a := div_mul_cancel₀ _ hb0
  have e1 : S.residueMap ((a : E) / b) * S.residueMap b = S.residueMap a := by
    rw [← hS.residueMap_mul _ (by rw [← SetLike.mem_coe, hS.localRing_eq]; exact ⟨a, b, hb, rfl⟩) _ (CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS b.2), hab]
  show z = CodimOne.CurvesInputs.residueRingHomOfQuotient hS (Ideal.Quotient.mk S.centrePrime a) / CodimOne.CurvesInputs.residueRingHomOfQuotient hS (Ideal.Quotient.mk S.centrePrime b)
  rw [CodimOne.CurvesInputs.residueRingHomOfQuotient, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk, eq_div_iff hrb]
  apply Subtype.ext
  show (z : Ω) * S.residueMap b = S.residueMap a
  rw [← hz, e1]

theorem _root_.Foliation.CodimOne.CurvesInputs.trdeg_fractionRing_quotient_centrePrime_eq_trdeg_residueField_of_isStdRg (hS : S.IsStandardRings) : Algebra.trdeg k (FractionRing (S.affineRing ⧸ S.centrePrime)) = Algebra.trdeg k S.residueField := by
  haveI := hS.centrePrime_isPrime
  letI := (CodimOne.CurvesInputs.residueRingHomOfQuotient hS).toAlgebra
  haveI := CodimOne.CurvesInputs.isFractionRing_quotient_centrePrime_residueField_of_isStdRg hS
  haveI : IsScalarTower k (S.affineRing ⧸ S.centrePrime) S.residueField := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    show algebraMap k Ω c = S.residueMap (algebraMap k E c)
    rw [hS.residueMap_algebraMap])
  exact ((FractionRing.algEquiv (S.affineRing ⧸ S.centrePrime) S.residueField).restrictScalars k).trdeg_eq

theorem _root_.Foliation.CodimOne.CurvesInputs.isLocalization_atPrime_centrePrime_O_of_isStdRg (hS : S.IsStandardRings) :
    @IsLocalization.AtPrime S.affineRing _ S.localRing _ (Subalgebra.inclusion (fun _ h => CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS h)).toRingHom.toAlgebra
      S.centrePrime hS.centrePrime_isPrime := by
  letI := (Subalgebra.inclusion (fun _ h => CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS h : S.affineRing ≤ S.localRing)).toRingHom.toAlgebra
  rw [IsLocalization.AtPrime, isLocalization_iff]
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} h => ?_⟩
  · have hy : (y : S.affineRing) ∉ S.centrePrime := y.2
    have hy0 := CodimOne.CurvesInputs.coe_ne_zero_of_notMem_centrePrime hy
    refine isUnit_iff_exists_inv.2 ⟨⟨_, CodimOne.CurvesInputs.inv_mem_O_of_notMem_centrePrime_of_isStdRg hS hy⟩, Subtype.ext ?_⟩
    show ((y : S.affineRing) : E) * ((y : S.affineRing) : E)⁻¹ = 1
    exact mul_inv_cancel₀ hy0
  · have hz : (z : E) ∈ (S.localRing : Set E) := z.2
    rw [hS.localRing_eq] at hz
    obtain ⟨a, b, hb, he⟩ := hz
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : E) * b = a
    rw [he, div_mul_cancel₀ _ (CodimOne.CurvesInputs.coe_ne_zero_of_notMem_centrePrime hb)]
  · have h' : (x : E) = (y : E) := congrArg (fun z : S.localRing => (z : E)) h
    have : x = y := Subtype.ext h'
    exact ⟨1, by rw [this]⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.height_centrePrime_eq_e_of_isStdRg (hS : S.IsStandardRings) : (S.centrePrime.height : WithBot ℕ∞) = S.dim := by
  haveI := hS.centrePrime_isPrime
  letI := (Subalgebra.inclusion (fun _ h => CodimOne.CurvesInputs.mem_O_of_mem_A_of_isStdRg hS h : S.affineRing ≤ S.localRing)).toRingHom.toAlgebra
  haveI := CodimOne.CurvesInputs.isLocalization_atPrime_centrePrime_O_of_isStdRg hS
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height S.centrePrime S.localRing, hS.localRing_dim]

theorem _root_.Foliation.CodimOne.CurvesInputs.trdeg_fractionRing_A_eq_trdeg_E_of_isStdRg (hS : S.IsStandardRings) : Algebra.trdeg k (FractionRing S.affineRing) = Algebra.trdeg k E := by
  let f : S.affineRing →+* S.functionField :=
    { toFun := fun a => ⟨a, hS.affineRing_le a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI := f.toAlgebra
  haveI : FaithfulSMul S.affineRing S.functionField := (faithfulSMul_iff_algebraMap_injective _ _).2 (fun a b h =>
    Subtype.ext (congrArg (fun x : S.functionField => (x : E)) h))
  haveI : IsFractionRing S.affineRing S.functionField := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hS.affineRing_fraction z z.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz)
  haveI : IsScalarTower k S.affineRing S.functionField := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : Algebra.trdeg k (FractionRing S.affineRing) = Algebra.trdeg k S.functionField :=
    ((FractionRing.algEquiv S.affineRing S.functionField).restrictScalars k).trdeg_eq
  haveI : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  have h2 : Algebra.trdeg S.functionField E = 0 := (trdeg_eq_zero_iff).2 inferInstance
  have h3 := trdeg_add_eq k S.functionField (A := E)
  rw [h2, add_zero] at h3
  rw [h1, h3]

theorem _root_.Foliation.CodimOne.CurvesInputs.trdeg_E_le_e_add_card_Idx_of_coefficientFieldLifts_of_isStdRg (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) :
    Algebra.trdeg k E ≤ ((S.dim + Fintype.card S.CoordIndex : ℕ) : Cardinal) := by
  haveI : CharZero k := hS.charZero
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  haveI : Algebra.FiniteType k S.affineRing := (Subalgebra.fg_iff_finiteType S.affineRing).1 hS.affineRing_fg
  haveI := hS.centrePrime_isPrime
  have hfin : Algebra.trdeg k (FractionRing S.affineRing) < ℵ₀ := by
    rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing]; exact trdeg_lt_aleph0_of_finiteType
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨h, d, hh, hd, hsum⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k S.affineRing n hn S.centrePrime hS.centrePrime_isPrime
  have he : h = S.dim := by
    have := CodimOne.CurvesInputs.height_centrePrime_eq_e_of_isStdRg hS
    rw [hh] at this
    exact_mod_cast this
  have hdle : (d : Cardinal) ≤ (Fintype.card S.CoordIndex : Cardinal) := by
    rw [← hd, CodimOne.CurvesInputs.trdeg_fractionRing_quotient_centrePrime_eq_trdeg_residueField_of_isStdRg hS]; exact CodimOne.CurvesInputs.trdeg_residueField_le_card_Idx_of_isStdRg hS h1
  have hdle' : d ≤ Fintype.card S.CoordIndex := by exact_mod_cast hdle
  rw [← CodimOne.CurvesInputs.trdeg_fractionRing_A_eq_trdeg_E_of_isStdRg hS, hn, ← hsum, he]
  exact_mod_cast Nat.add_le_add_left hdle' S.dim

end Foliation.Curves.LocalToGlobal
