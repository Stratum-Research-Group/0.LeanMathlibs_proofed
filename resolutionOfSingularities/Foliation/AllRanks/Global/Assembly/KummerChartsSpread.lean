import Foliation.AllRanks.Global.Assembly.SeparatednessStatements
import Foliation.AllRanks.Global.Assembly.ChartGaloisGroup
import Foliation.AllRanks.Global.InvariantIdeals.LocalizationAwayLemmas
import Foliation.AllRanks.Global.FieldCriterion.TransportOfGoodCovers
import Foliation.AllRanks.Local.Uniformization.EveryValuation
import Foliation.AllRanks.Local.GradedData.HenselizationIndEtale
import Foliation.Curves.LocalToGlobal.ChartLocalization
import Foliation.Compat.Algebra.FiniteCoverOfSpectrum

open Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Statement.RationalCharts Foliation.AllRanks.Global.InvariantIdeals

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section Gen

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coe_ne_zero_of_notMem {B : Subalgebra k K} {p : Ideal B} {b : B} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem integralClosureInField_mono_field (K : IntermediateField k E) (C : Subalgebra k K) {N N' : IntermediateField k E}
    (h : N ≤ N') : integralClosureInField K C N ≤ integralClosureInField K C N' :=
  fun _ hx => Algebra.mem_inf.2 ⟨(Algebra.mem_inf.1 hx).1, h (Algebra.mem_inf.1 hx).2⟩

theorem integralClosureInField_mono_ring (K : IntermediateField k E) {C C' : Subalgebra k K} (h : C ≤ C')
    (N : IntermediateField k E) : integralClosureInField K C N ≤ integralClosureInField K C' N := fun _ hx =>
  Algebra.mem_inf.2 ⟨isIntegral_of_le_subalgebra (Subalgebra.map_mono h) (Algebra.mem_inf.1 hx).1,
    (Algebra.mem_inf.1 hx).2⟩

theorem toE_le_integralClosureInField (K : IntermediateField k E) (C : Subalgebra k K) {N : IntermediateField k E}
    (hKN : K ≤ N) : Statement.mapToExtension K C ≤ integralClosureInField K C N := fun x hx => by
  refine Algebra.mem_inf.2 ⟨?_, ?_⟩
  · show x ∈ integralClosure (Statement.mapToExtension K C) E
    exact (integralClosure (Statement.mapToExtension K C) E).algebraMap_mem ⟨x, hx⟩
  · obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx
    exact hKN y.2

theorem integralClosureInField_away (K : IntermediateField k E) (A : Subalgebra k K) (N : IntermediateField k E) (hKN : K ≤ N)
    {a : K} (ha : a ∈ A) (ha0 : a ≠ 0) :
    integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) N = Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A N) ((a : K) : E) := by
  have hfr : fractionFieldIn (Statement.mapToExtension K A) ≤ N := IntermediateField.adjoin_le_iff.2 (fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx
    exact hKN y.2)
  have haE : ((a : K) : E) ∈ Statement.mapToExtension K A := Subalgebra.mem_map.2 ⟨a, ha, rfl⟩
  have ha0E : ((a : K) : E) ≠ 0 := fun h => ha0 (by exact_mod_cast h)
  rw [integralClosureInField_eq_normalizationIn, FieldCriterion.toE_away, normalizationIn_awayIn hfr haE ha0E, ← integralClosureInField_eq_normalizationIn]
  unfold awayIn Curves.GaloisCharts.awaySubalgebra
  rw [Set.union_singleton]

noncomputable def toIntegralClosureInField (K : IntermediateField k E) (C : Subalgebra k K) (N : IntermediateField k E) (hKN : K ≤ N) :
    C →ₐ[k] integralClosureInField K C N :=
  (K.val.comp C.val).codRestrict (integralClosureInField K C N)
    (fun c => toE_le_integralClosureInField K C hKN (Subalgebra.mem_map.2 ⟨(c : K), c.2, rfl⟩))

theorem isIntegral_toE_iff (K : IntermediateField k E) (C : Subalgebra k K) (z : E) :
    IsIntegral (Statement.mapToExtension K C) z ↔ IsIntegral C z := by
  let e := Subalgebra.equivMapOfInjective C K.val K.val.injective
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id E) (RingHom.ext fun y => by
      show (((e.symm y : C) : K) : E) = (y : E)
      conv_rhs => rw [← e.apply_symm_apply y]
      rfl) h
  · intro h
    exact IsIntegral.map_of_comp_eq e.toRingHom (RingHom.id E) (RingHom.ext fun y => rfl) h

theorem exists_mul_isIntegral_of_locAt (K : IntermediateField k E) (B : Subalgebra k K) (p : Ideal B) [hp : p.IsPrime] {z : E}
    (hz : IsIntegral (Statement.mapToExtension K (Desingularization.LogRegularModels.localizationAt B p)) z) : ∃ b : B, b ∉ p ∧ IsIntegral (Statement.mapToExtension K B) (((b : K) : E) * z) := by
  letI := Curves.LocalToGlobal.locAtAlgebra B p
  haveI := Curves.LocalToGlobal.isLocalization_localizationAt B p
  haveI : IsScalarTower B (Desingularization.LogRegularModels.localizationAt B p) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨m, hm⟩, hint⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl z
    ((isIntegral_toE_iff K _ z).1 hz)
  refine ⟨m, hm, (isIntegral_toE_iff K B _).2 ?_⟩
  rw [Submonoid.smul_def, Algebra.smul_def] at hint
  exact hint

theorem integralClosureInField_isLocalization (K : IntermediateField k E) (B : Subalgebra k K) (p : Ideal B) [hp : p.IsPrime]
    (N : IntermediateField k E) (hKN : K ≤ N) :
    letI := (Subalgebra.inclusion (integralClosureInField_mono_ring K (Curves.LocalToGlobal.le_localizationAt B p) N)).toRingHom.toAlgebra
    IsLocalization (p.primeCompl.map (toIntegralClosureInField K B N hKN)) (integralClosureInField K (Desingularization.LogRegularModels.localizationAt B p) N) := by
  letI := (Subalgebra.inclusion (integralClosureInField_mono_ring K (Curves.LocalToGlobal.le_localizationAt B p) N)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, b, hb, rfl⟩
    have hinv : (((b : K)⁻¹ : K) : E) ∈ integralClosureInField K (Desingularization.LogRegularModels.localizationAt B p) N :=
      toE_le_integralClosureInField K _ hKN (Subalgebra.mem_map.2 ⟨(b : K)⁻¹, Curves.LocalToGlobal.inv_mem_localizationAt B p b hb, rfl⟩)
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : integralClosureInField K (Desingularization.LogRegularModels.localizationAt B p) N) (Subtype.ext ?_)
    show ((b : K) : E) * (((b : K)⁻¹ : K) : E) = 1
    rw [IntermediateField.coe_inv, mul_inv_cancel₀ (by exact_mod_cast coe_ne_zero_of_notMem hb)]
  · intro z
    obtain ⟨b, hb, hint⟩ := exists_mul_isIntegral_of_locAt K B p (Algebra.mem_inf.1 z.2).1
    have hmem : ((b : K) : E) * (z : E) ∈ integralClosureInField K B N :=
      Algebra.mem_inf.2 ⟨hint, N.mul_mem (hKN (b : K).2) (Algebra.mem_inf.1 z.2).2⟩
    refine ⟨⟨⟨_, hmem⟩, ⟨toIntegralClosureInField K B N hKN b, b, hb, rfl⟩⟩, Subtype.ext ?_⟩
    show (z : E) * ((b : K) : E) = ((b : K) : E) * (z : E)
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : x = y := Subtype.ext (congrArg Subtype.val hxy : _)
    rw [this]

theorem formallyEtale_localization_of_square {S T SR TR : Subalgebra k E} (hST : S ≤ T) (hS : S ≤ SR) (hT : T ≤ TR) (hle : SR ≤ TR)
    (MS : Submonoid S) (MT : Submonoid T)
    (hSloc : letI := (Subalgebra.inclusion hS).toRingHom.toAlgebra; IsLocalization MS SR)
    (hTloc : letI := (Subalgebra.inclusion hT).toRingHom.toAlgebra; IsLocalization MT TR)
    (hET : (Subalgebra.inclusion hle).toRingHom.Etale)
    (Q : Ideal T) [hQ : Q.IsPrime] (hdisj : Disjoint (MT : Set T) (Q : Set T)) :
    letI := (Subalgebra.inclusion hST).toRingHom.toAlgebra
    Algebra.FormallyEtale S (Localization.AtPrime Q) := by
  letI : Algebra S T := (Subalgebra.inclusion hST).toRingHom.toAlgebra
  letI : Algebra S SR := (Subalgebra.inclusion hS).toRingHom.toAlgebra
  letI : Algebra T TR := (Subalgebra.inclusion hT).toRingHom.toAlgebra
  letI : Algebra SR TR := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI : Algebra S TR := (Subalgebra.inclusion (hS.trans hle)).toRingHom.toAlgebra
  haveI : IsScalarTower S SR TR := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower S T TR := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := hSloc
  haveI := hTloc
  haveI : Algebra.FormallyEtale S SR := Algebra.FormallyEtale.of_isLocalization MS
  haveI : Algebra.Etale SR TR := hET
  haveI : Algebra.FormallyEtale S TR := Algebra.FormallyEtale.comp S SR TR
  haveI hQ' : (Q.map (algebraMap T TR)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint MT TR Q hQ hdisj
  have hcomap : (Q.map (algebraMap T TR)).comap (algebraMap T TR) = Q := by
    first
    | exact IsLocalization.under_map_of_isPrime_disjoint MT TR Q hQ hdisj
    | exact IsLocalization.under_map_of_isPrime_disjoint MT TR hQ hdisj
  haveI : Algebra.FormallyEtale TR (Localization.AtPrime (Q.map (algebraMap T TR))) :=
    Algebra.FormallyEtale.of_isLocalization (Q.map (algebraMap T TR)).primeCompl
  haveI : Algebra.FormallyEtale S (Localization.AtPrime (Q.map (algebraMap T TR))) :=
    Algebra.FormallyEtale.comp S TR _
  haveI hat : IsLocalization.AtPrime (Localization.AtPrime (Q.map (algebraMap T TR))) Q := by
    have h1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization MT
      (Localization.AtPrime (Q.map (algebraMap T TR))) (Q.map (algebraMap T TR))
    have h2 : ((Q.map (algebraMap T TR)).comap (algebraMap T TR)).primeCompl = Q.primeCompl :=
      Submonoid.ext fun x => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hcomap]
    show IsLocalization Q.primeCompl _
    rw [← h2]
    exact h1
  haveI : IsScalarTower S T (Localization.AtPrime (Q.map (algebraMap T TR))) :=
    IsScalarTower.of_algebraMap_eq fun s => by
      rw [IsScalarTower.algebraMap_apply S TR (Localization.AtPrime (Q.map (algebraMap T TR))) s,
        IsScalarTower.algebraMap_apply T TR (Localization.AtPrime (Q.map (algebraMap T TR)))
          (algebraMap S T s), ← IsScalarTower.algebraMap_apply S T TR s]
  let e : Localization.AtPrime (Q.map (algebraMap T TR)) ≃ₐ[T] Localization.AtPrime Q :=
    IsLocalization.algEquiv Q.primeCompl _ _
  exact Algebra.FormallyEtale.of_equiv (e.restrictScalars S)

theorem integralClosureInField_etale_exponentSpread (K : IntermediateField k E) (B : Subalgebra k K) (hBc : IsAffineChart B)
    {L M : IntermediateField k E} (hKL : K ≤ L) (hLM : L ≤ M)
    (hfinL : FiniteDimensional K (IntermediateField.extendScalars hKL))
    (hfinM : FiniteDimensional K (IntermediateField.extendScalars (hKL.trans hLM)))
    (hloc : ∀ R ∈ spec B, ∃ hle : integralClosureInField K R L ≤ integralClosureInField K R M, (Subalgebra.inclusion hle).toRingHom.Etale)
    [CharZero k] :
    (Subalgebra.inclusion (integralClosureInField_mono_field K B hLM)).toRingHom.Etale := by
  classical
  have hKM : K ≤ M := hKL.trans hLM
  obtain ⟨hBK, hBfg, hBfr, hBic⟩ := Local.Uniformization.toE_fg_isIntegrallyClosed_of_isChart (K := K) hBc
  have hSfg : (integralClosureInField K B L).FG :=
    normalizationIn_fg_of_fraction K (Statement.mapToExtension K B) (fun x hx => hBK hx) hBfr hBfg hBic L hKL hfinL
  have hTfg : (integralClosureInField K B M).FG :=
    normalizationIn_fg_of_fraction K (Statement.mapToExtension K B) (fun x hx => hBK hx) hBfr hBfg hBic M hKM hfinM
  letI : Algebra (integralClosureInField K B L) (integralClosureInField K B M) :=
    (Subalgebra.inclusion (integralClosureInField_mono_field K B hLM)).toRingHom.toAlgebra
  show Algebra.Etale (integralClosureInField K B L) (integralClosureInField K B M)
  haveI : IsScalarTower k (integralClosureInField K B L) (integralClosureInField K B M) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType k (integralClosureInField K B L) := (Subalgebra.fg_iff_finiteType _).1 hSfg
  haveI : Algebra.FiniteType k (integralClosureInField K B M) := (Subalgebra.fg_iff_finiteType _).1 hTfg
  haveI : IsNoetherianRing (integralClosureInField K B L) := Algebra.FiniteType.isNoetherianRing k _
  haveI : Algebra.FiniteType (integralClosureInField K B L) (integralClosureInField K B M) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  haveI : Algebra.FinitePresentation (integralClosureInField K B L) (integralClosureInField K B M) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  haveI : Algebra.FormallyEtale (integralClosureInField K B L) (integralClosureInField K B M) := by
    refine Algebra.etaleLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun Q => ?_)
    show Algebra.FormallyEtale (integralClosureInField K B L) (Localization.AtPrime Q.asIdeal)
    let p : Ideal B := Q.asIdeal.comap (toIntegralClosureInField K B M hKM).toRingHom
    haveI hp : p.IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨hle, hET⟩ := hloc (Desingularization.LogRegularModels.localizationAt B p) ⟨p, hp, rfl⟩
    have hdisj : Disjoint ((p.primeCompl.map (toIntegralClosureInField K B M hKM) : Submonoid (integralClosureInField K B M)) : Set (integralClosureInField K B M))
        (Q.asIdeal : Set (integralClosureInField K B M)) := by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨b, hb, rfl⟩ hbQ
      exact hb hbQ
    exact formallyEtale_localization_of_square (integralClosureInField_mono_field K B hLM) (integralClosureInField_mono_ring K (Curves.LocalToGlobal.le_localizationAt B p) L)
      (integralClosureInField_mono_ring K (Curves.LocalToGlobal.le_localizationAt B p) M) hle _ _ (integralClosureInField_isLocalization K B p L hKL)
      (integralClosureInField_isLocalization K B p M hKM) hET Q.asIdeal hdisj
  exact { formallyEtale := inferInstance, finitePresentation := inferInstance }

theorem finiteDimensional_of_isKummerRadicalExtension (K : IntermediateField k E) {L : IntermediateField k E} (hKL : K ≤ L) (hKum : IsKummerRadicalExtension K L) :
    FiniteDimensional K (IntermediateField.extendScalars hKL) := by
  obtain ⟨t, h, e, he, -, rfl⟩ := hKum
  obtain ⟨hfin, hint⟩ := finite_kummerRoots K h e he
  haveI : Finite {z : E | ∃ a, z ^ e a = ((h a : K) : E)} := hfin.to_subtype
  have heq : IntermediateField.extendScalars hKL =
      IntermediateField.adjoin K {z : E | ∃ a, z ^ e a = ((h a : K) : E)} :=
    IntermediateField.ext fun x => by first | exact Iff.rfl | simp
  rw [heq]
  exact IntermediateField.finiteDimensional_adjoin hint

theorem exists_finite_stable_of_isKummerRadicalExtension_sup (K : IntermediateField k E) {L L' : IntermediateField k E} (hKL : K ≤ L)
    (hKum : IsKummerRadicalExtension K L) (hKum' : IsKummerRadicalExtension K L') :
    ∃ N : IntermediateField K E, FiniteDimensional K N ∧ L ⊔ L' = N.restrictScalars k ∧
      ∀ σ : E ≃ₐ[K] E, ∀ z ∈ N, σ z ∈ N := by
  obtain ⟨t, h, e, he, -, rfl⟩ := hKum
  obtain ⟨t', h', e', he', -, rfl⟩ := hKum'
  obtain ⟨hfin, hint⟩ := finite_kummerRoots K h e he
  obtain ⟨hfin', hint'⟩ := finite_kummerRoots K h' e' he'
  set S := {z : E | ∃ a, z ^ e a = ((h a : K) : E)} with hS
  set S' := {z : E | ∃ a, z ^ e' a = ((h' a : K) : E)} with hS'
  haveI : Finite ↥(S ∪ S') := (hfin.union hfin').to_subtype
  refine ⟨IntermediateField.adjoin K (S ∪ S'), IntermediateField.finiteDimensional_adjoin
    (fun z hz => hz.elim (hint z) (hint' z)), le_antisymm ?_ ?_, ?_⟩
  · exact sup_le (fun x hx => IntermediateField.adjoin.mono K S (S ∪ S') Set.subset_union_left hx)
      (fun x hx => IntermediateField.adjoin.mono K S' (S ∪ S') Set.subset_union_right hx)
  · have hK : K ≤ (IntermediateField.adjoin K S).restrictScalars k ⊔
        (IntermediateField.adjoin K S').restrictScalars k := hKL.trans le_sup_left
    have hle : IntermediateField.adjoin K (S ∪ S') ≤ IntermediateField.extendScalars hK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | hz)
      · exact (le_sup_left : (IntermediateField.adjoin K S).restrictScalars k ≤ _)
          (IntermediateField.subset_adjoin K S hz)
      · exact (le_sup_right : (IntermediateField.adjoin K S').restrictScalars k ≤ _)
          (IntermediateField.subset_adjoin K S' hz)
    exact fun x hx => hle hx
  · intro σ z hz
    have hz' : σ z ∈ (IntermediateField.adjoin K (S ∪ S')).map σ.toAlgHom :=
      (IntermediateField.mem_map _).2 ⟨z, hz, rfl⟩
    rw [IntermediateField.adjoin_map] at hz'
    refine IntermediateField.adjoin.mono K _ _ ?_ hz'
    rintro _ ⟨y, hy | hy, rfl⟩
    · obtain ⟨a, ha⟩ := hy
      exact Or.inl ⟨a, by rw [← map_pow, ha]; exact σ.commutes (h a)⟩
    · obtain ⟨a, ha⟩ := hy
      exact Or.inr ⟨a, by rw [← map_pow, ha]; exact σ.commutes (h' a)⟩

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

theorem kummerChartsSpread : KummerChartsSpread.{u} := by
  intro k E _ _ _ _ _ _ K hKE A A' L L' hA hA' hKL hKL' hKum hKum' hD hD' hcomp a a' ha ha' ha0 ha0' hB
  classical
  have hBc : IsAffineChart (Desingularization.SemistableReduction.BirationalAlgebra.away A a) := ((Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k).away_chart hA ha ha0).1
  obtain ⟨hBK, hBfg, hBfr, hBic⟩ := Local.Uniformization.toE_fg_isIntegrallyClosed_of_isChart (K := K) hBc
  obtain ⟨N, hNfin, hMN, hNst⟩ := exists_finite_stable_of_isKummerRadicalExtension_sup K hKL hKum hKum'
  have hKM : K ≤ L ⊔ L' := hKL.trans le_sup_left
  have hfinM : FiniteDimensional K (IntermediateField.extendScalars hKM) := by
    have heq : IntermediateField.extendScalars hKM = N := IntermediateField.ext fun x => by
      show x ∈ L ⊔ L' ↔ x ∈ N
      rw [hMN]
      rfl
    rw [heq]
    exact hNfin
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact normalizationIn_fg_of_fraction K (Statement.mapToExtension K _) (fun x hx => hBK hx) hBfr hBfg hBic (L ⊔ L') hKM hfinM
  · apply Local.GradedData.isIntegrallyClosed_of_div_integral
    intro x a0 b0 ha0' hb0 hb00 hxb hint
    have hx : x = a0 * b0⁻¹ := by rw [← hxb, mul_assoc, mul_inv_cancel₀ hb00, mul_one]
    refine normalizationIn_integrallyClosed (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A a)) (L ⊔ L') x ?_ hint
    rw [hx]
    exact (fractionFieldIn _).mul_mem (mem_fractionFieldIn_of_mem _ ha0') ((fractionFieldIn _).inv_mem (mem_fractionFieldIn_of_mem _ hb0))
  · intro σ z hz
    obtain ⟨hzi, hzM⟩ := Algebra.mem_inf.1 hz
    refine Algebra.mem_inf.2 ⟨?_, ?_⟩
    · show IsIntegral (Statement.mapToExtension K (Desingularization.SemistableReduction.BirationalAlgebra.away A a)) (σ z)
      exact IsIntegral.map_of_comp_eq (RingHom.id _) σ.toRingHom (RingHom.ext fun y => by
        obtain ⟨c, -, hc⟩ := Subalgebra.mem_map.1 y.2
        show (y : E) = σ (y : E)
        rw [← hc]
        exact (σ.commutes c).symm) hzi
    · have hzN : z ∈ N := by
        have h1 : z ∈ L ⊔ L' := hzM
        rw [hMN] at h1
        exact h1
      show σ z ∈ L ⊔ L'
      rw [hMN]
      exact hNst σ z hzN
  · have e1 : Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) ((a : K) : E) = integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) L :=
      (integralClosureInField_away K A L hKL ha ha0).symm
    have e2 : Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A' L') ((a' : K) : E) = integralClosureInField K (Desingularization.SemistableReduction.BirationalAlgebra.away A a) L' := by
      rw [hB]
      exact (integralClosureInField_away K A' L' hKL' ha' ha0').symm
    rw [e1, e2]
    have hspec : ∀ R ∈ spec (Desingularization.SemistableReduction.BirationalAlgebra.away A a), R ∈ spec A ∧ R ∈ spec A' := fun R hR =>
      ⟨(Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away ha ha0 hR).1, (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away ha' ha0' (hB ▸ hR)).1⟩
    refine ⟨integralClosureInField_mono_field K _ le_sup_left, integralClosureInField_mono_field K _ le_sup_right, ?_, ?_⟩
    · exact integralClosureInField_etale_exponentSpread K _ hBc hKL le_sup_left (finiteDimensional_of_isKummerRadicalExtension K hKL hKum) hfinM (fun R hR => by
        obtain ⟨hle, hle', h1, h2⟩ := hcomp R (hspec R hR).1 (hspec R hR).2
        exact ⟨hle, h1⟩)
    · exact integralClosureInField_etale_exponentSpread K _ hBc hKL' le_sup_right (finiteDimensional_of_isKummerRadicalExtension K hKL' hKum') hfinM (fun R hR => by
        obtain ⟨hle, hle', h1, h2⟩ := hcomp R (hspec R hR).1 (hspec R hR).2
        exact ⟨hle', h2⟩)

end Foliation.AllRanks.Global.Assembly
