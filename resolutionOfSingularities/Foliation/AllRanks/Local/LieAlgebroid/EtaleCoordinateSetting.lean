import Foliation.AllRanks.Local.TerminalCase.SettingOfData

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Curves.Local.BoundedCase Statement.RationalCharts Slicing LieAlgebroid Curves.LocalToGlobal GradedData TowerCharts TerminalCase

set_option linter.style.haveILetI false

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem exists_localSetting_of_rlData [CharZero k] {n ρ : ℕ} (D : UniformizationData k Ω E) (hV : D.IsValid n ρ) (F : MonomialFrame D.residueField)
    (hStd : IsStandardFramedSetup D.residueField F) (T : BlockTower Ω) (nz : ℕ) (z : Fin nz → Ω) (T' : BlockTower Ω) (hT : IsMaxThickTowerWithDenseBlock D.residueField F T z T')
    (e' : ℕ) (nl : Fin e' → E) (bl : Fin e' → Fin D.numBoundary → ℤ) (hP : IsHomogeneousParameterCompletion D nl bl) :
    ∃ (Osh : Subalgebra k E) (ev : E → Ω) (lx : Fin F.valueRank → E) (lt : Fin F.residueTrdeg → E) (ly : T'.Index → E),
      IsGradedStandard (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) := by
  classical
  have hchar : CharZero k := inferInstance
  have hGr := validDataHaveGradedBoundary.{u}
  have hB : D.IsValidWithoutGoodOrDensity n ρ := hV.1.toIsValidWithoutGoodOrDensity
  obtain ⟨hreg, nb, lb, hnb, hlb, hspan, hdim⟩ := hP.isRegularSystem
  haveI := hreg
  haveI : IsLocalRing D.boundaryNormalization := inferInstance
  haveI : IsIntegrallyClosed D.boundaryNormalization := Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  haveI : IsAlgClosed Ω := hB.algClosedΩ
  haveI : IsAlgClosed E := hB.isAlgClosed
  obtain ⟨hKT1, hKT2, hadd, hmul, halg, hker⟩ := sharpResidue_isResidueMap hB
  obtain ⟨Osh, ev, hle, hHens, hIE, -, hevadd, hevmul, hevalg, hevmem, hevsurj, hevρ⟩ :=
    existsStrictHenselizationInAlgClosure k Ω E D.boundaryNormalization D.residueField (sharpResidue D) hKT1 hKT2 hadd hmul halg hker
  have hOs : ∀ h ∈ D.localRing, h ∈ D.boundaryNormalization := fun h hh => TowerCharts.mem_boundaryNormalization_of_mem_O hB hh
  have hOsh : ∀ h ∈ D.localRing, h ∈ Osh := fun h hh => hle (hOs h hh)
  have hevO : ∀ h ∈ D.localRing, ev h = sharpResidue D h := fun h hh => hevρ h (hOs h hh)

  set S0 := settingOfData D F T nz z T' e' nl Osh ev 0 0 0 with hS0
  have hpT : S0.centrePrime.IsPrime := hB.supportPrime_isPrime
  have hOeq : (S0.localRing : Set E) = {w | ∃ a b : S0.affineRing, b ∉ S0.centrePrime ∧ w = (a : E) / (b : E)} :=
    Set.ext fun w => mem_O_iff_frac hB w
  have hsurj : ∀ a ∈ S0.residueField, ∃ h ∈ S0.localRing, S0.residueMap h = a := by
    intro a ha
    obtain ⟨x, y, hy, rfl⟩ := exists_frac_of_mem_KT hB ha
    refine ⟨_, frac_mem_O hB x y hy, ?_⟩
    show ev _ = _
    rw [hevO _ (frac_mem_O hB x y hy), sharpResidue_frac hB x y hy]
  have hzero : ∀ h ∈ S0.localRing, S0.residueMap h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ S0.localRing) := by
    intro h hh
    show ev h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ D.localRing)
    rw [hevO h hh, isResidue_zero_iff hB (sharpResidue_spec hB (hOs h hh))]
    exact isInMaximalIdeal_iff_eq_zero_or_inv_not_mem_O hB hh

  have hcX : ∀ i, F.valueCoord i ∈ D.residueField ∧ F.valueCoord i ≠ 0 := fun i => ⟨hStd.2.valueCoord_mem i, hStd.2.valueCoord_ne_zero i⟩
  have hcT : ∀ j, F.residueCoord j ∈ D.residueField ∧ F.residueCoord j ≠ 0 := by
    intro j
    refine ⟨hStd.2.residueCoord_mem j, fun h0 => ?_⟩
    have h1 := hStd.2.residueCoord_algIndep (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
    rw [MvPolynomial.aeval_X, h0, norm_zero] at h1
    exact zero_ne_one h1
  have hcY : ∀ p : T'.Index, T'.elemAt p ∈ D.residueField ∧ T'.elemAt p ≠ 0 := yy_mem_ne_zero hT
  choose ax bx hax hbx hx using fun i => exists_lift_div_of_ne_zero S0 hpT hOeq hsurj hzero (hcX i).1 (hcX i).2
  choose at' bt hat hbt ht using fun j => exists_lift_div_of_ne_zero S0 hpT hOeq hsurj hzero (hcT j).1 (hcT j).2
  choose ay by' hay hby hy using fun p => exists_lift_div_of_ne_zero S0 hpT hOeq hsurj hzero (hcY p).1 (hcY p).2
  set S := settingOfData D F T nz z T' e' nl Osh ev (fun i => (ax i : E) / (bx i : E)) (fun j => (at' j : E) / (bt j : E))
    (fun p => (ay p : E) / (by' p : E)) with hS
  obtain ⟨hg2, hg3⟩ := hGr k Ω E D n ρ hB
  have hnL : ∀ (i : Fin (D.numBoundary + e')) (h : (i : ℕ) < D.numBoundary), S.regularParams i = D.n ⟨i, h⟩ := fun i h => fin_append_of_lt D.n nl i h
  have hnR : ∀ j : Fin e', S.regularParams (Fin.natAdd D.numBoundary j) = nl j := fun j => Fin.append_right D.n nl j
  have hnC : ∀ i : Fin D.numBoundary, S.regularParams (Fin.castAdd e' i) = D.n i := fun i => Fin.append_left D.n nl i
  have hmon : ∀ a, boundaryMonomial S a = Slicing.laurentMonomial D.n (exponentHead a) := fun a => boundaryMonomial_settingOfData D F T nz z T' e' nl Osh ev _ _ _ a
  have hAO : ∀ a : D.A, (a : E) ∈ D.localRing := fun a => TowerCharts.mem_O_of_mem_A hB a.2
  refine ⟨Osh, ev, fun i => (ax i : E) / (bx i : E), fun j => (at' j : E) / (bt j : E),
    fun p => (ay p : E) / (by' p : E), ⟨⟨hchar, hStd, hT, hB.isAlgClosed, hB.isAlgebraic, hB.K_fg, hB.A_subset_K, hB.A_fg, hB.K_eq_fractions, hB.supportPrime_isPrime,
    hOeq, isIntegrallyClosed_O hB, ?Odim, fun h hh => ?resmem, hsurj, fun a ha b hb => hevadd a (hOsh a ha) b (hOsh b hb),
    fun a ha b hb => hevmul a (hOsh a ha) b (hOsh b hb), hevalg, hzero, Nat.le_add_right _ _, hB.isWeakKummerData.1, ?Gmem,
    ?Oseq, ?nmem, ?Oreg, fun h hh => ?evOs, hle, hHens, ⟨hle, hIE⟩, hevadd, hevmul, hevalg, hevmem, hevsurj,
    fun h _ => rfl, ?lfrac, ?lres, ?wA⟩, ?nhom, ?kum, ?grd, hB.A_isIntegrallyClosed⟩⟩
  case Odim =>
    show ringKrullDim D.localRing = ((D.numBoundary + e' : ℕ) : WithBot ℕ∞)
    letI : Algebra D.localRing D.boundaryNormalization := (Subalgebra.inclusion (fun h hh => hOs h hh)).toRingHom.toAlgebra
    haveI : FaithfulSMul D.localRing D.boundaryNormalization := (faithfulSMul_iff_algebraMap_injective _ _).2
      (Subalgebra.inclusion_injective _)
    haveI : Algebra.IsIntegral D.localRing D.boundaryNormalization := ⟨fun x => by
      obtain ⟨p, hp, hev⟩ := x.2.1
      refine ⟨p, hp, Subtype.ext ?_⟩
      have := Polynomial.hom_eval₂ p (algebraMap D.localRing D.boundaryNormalization) (algebraMap D.boundaryNormalization E) x
      show (algebraMap D.boundaryNormalization E) _ = (algebraMap D.boundaryNormalization E) 0
      rw [this, map_zero]; convert hev using 2 <;> first | rfl | exact RingHom.ext (fun _ => rfl)⟩
    rw [← Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.ringKrullDim_eq_of_isIntegral D.localRing D.boundaryNormalization, ← hdim]
    rfl
  case resmem =>
    show ev h ∈ D.residueField
    rw [hevO h hh]; exact hKT1 h (hOs h hh)
  case Gmem =>
    intro i hi
    show S.regularParams i ^ D.rootOrder ∈ D.localRing
    rw [hnL i hi, hB.isWeakKummerData.2.2.1 ⟨i, hi⟩]
    exact hB.isWeakKummerData.2.1 _
  case Oseq =>
    ext h
    show (IsIntegral D.localRing h ∧ h ∈ D.adjoinBoundary) ↔ (h ∈ IntermediateField.adjoin D.K {v | ∃ i : Fin (D.numBoundary + e'),
      (i : ℕ) < D.numBoundary ∧ v = S.regularParams i} ∧ IsIntegral D.localRing h)
    have hset : {v | ∃ i : Fin (D.numBoundary + e'), (i : ℕ) < D.numBoundary ∧ v = S.regularParams i} = Set.range D.n := by
      ext v
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, (hnL i hi).symm⟩
      · rintro ⟨i, rfl⟩; exact ⟨Fin.castAdd e' i, i.2, (hnC i).symm⟩
    rw [hset]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩
  case nmem =>
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · show S.regularParams (Fin.castAdd e' i) ∈ D.boundaryNormalization
      rw [hnC, ← hnb i]; exact (nb i).2
    · show S.regularParams (Fin.natAdd D.numBoundary j) ∈ D.boundaryNormalization
      rw [hnR]; exact (hP.mem_maxIdeal j).1
  case Oreg =>
    refine ⟨hreg, ?_, ?_⟩
    · show Ideal.span {a : D.boundaryNormalization | ∃ i, (a : E) = S.regularParams i} = maximalIdeal D.boundaryNormalization
      rw [← hspan]
      congr 1
      ext a
      constructor
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · intro hi; left; exact ⟨i, Subtype.ext (by rw [hnb, hi, hnC])⟩
        · intro hi; right; exact ⟨j, Subtype.ext (by rw [hlb, hi, hnR])⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨Fin.castAdd e' i, by rw [hnC, hnb]⟩
        · exact ⟨Fin.natAdd D.numBoundary j, by rw [hnR, hlb]⟩
    · show ringKrullDim D.boundaryNormalization = ((D.numBoundary + e' : ℕ) : WithBot ℕ∞)
      rw [← hdim]; rfl
  case evOs =>
    show ev h ∈ D.residueField
    rw [hevρ h hh]; exact hKT1 h hh
  case lfrac =>
    rintro ((i | j | p))
    · exact ⟨ax i, bx i, hax i, hbx i, rfl⟩
    · exact ⟨at' j, bt j, hat j, hbt j, rfl⟩
    · exact ⟨ay p, by' p, hay p, hby p, rfl⟩
  case lres =>
    rintro ((i | j | p))
    · exact hx i
    · exact ht j
    · exact hy p
  case wA =>
    intro h hh
    show 0 ≤ addVal (ev h)
    apply TerminalCase.nu_nonneg_of_norm_le_one
    rw [hevO h (hAO ⟨h, hh⟩), sharpResidue_coe hB ⟨h, hh⟩]
    exact hB.norm_le_one _
  case nhom => exact isHomog_settingOfData_n D F T nz z T' e' nl Osh ev _ _ _ hP.isHomogeneous
  case kum => exact kummerIndependent_settingOfData D F T nz z T' e' nl Osh ev _ _ _ hg2
  case grd => exact homogeneousDecomp_settingOfData D F T nz z T' e' nl Osh ev _ _ _ hg3

end Foliation.AllRanks.Local.LieAlgebroid
