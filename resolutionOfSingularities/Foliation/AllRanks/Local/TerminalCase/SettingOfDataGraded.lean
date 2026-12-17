import Foliation.AllRanks.Local.TerminalCase.SharpResidueMap
import Foliation.Curves.LocalToGlobal.StrictHenselisationExists
import Foliation.Curves.LocalToGlobal.ResidueLifts
import Foliation.Compat.Algebra.KrullDimAndTrdeg
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Curves.Local.BoundedCase Statement.RationalCharts Slicing LieAlgebroid Curves.LocalToGlobal GradedData TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def HasGradedBoundary (D : UniformizationData k Ω E) : Prop :=
  (∀ (s : Finset (Fin D.numBoundary → ℤ)) (c : (Fin D.numBoundary → ℤ) → E), (∀ a ∈ s, c a ∈ D.K) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Slicing.laurentMonomial D.n (a - b) ∉ D.K) → ∑ a ∈ s, c a * Slicing.laurentMonomial D.n a = 0 → ∀ a ∈ s, c a = 0) ∧
    ∀ h ∈ D.boundaryNormalization, ∃ (s : Finset (Fin D.numBoundary → ℤ)) (f : (Fin D.numBoundary → ℤ) → E),
      (∀ a ∈ s, f a ∈ D.boundaryNormalization ∧ Slicing.IsHomogeneousOfDegree D a (f a)) ∧ h = ∑ a ∈ s, f a

def ValidDataHaveGradedBoundary : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ), D.IsValidWithoutGoodOrDensity n ρ → HasGradedBoundary D

noncomputable def settingOfData (D : UniformizationData k Ω E) (F : MonomialFrame D.residueField) (T : BlockTower Ω) (nz : ℕ) (z : Fin nz → Ω) (T' : BlockTower Ω)
    (e' : ℕ) (nl : Fin e' → E) (Osh : Subalgebra k E) (ev : E → Ω) (lx : Fin F.valueRank → E) (lt : Fin F.residueTrdeg → E)
    (ly : T'.Index → E) : StrictHenselianSetting k Ω E where
  residueField := D.residueField
  frame := F
  thickTower := T
  denseBlockLength := nz
  denseBlock := z
  extendedTower := T'
  functionField := D.K
  affineRing := D.A
  centrePrime := D.supportPrime
  localRing := D.localRing
  residueMap := ev
  dim := D.numBoundary + e'
  numRoots := D.numBoundary
  rootDegree := D.rootOrder
  regularParams := Fin.append D.n nl
  kummerNormalization := D.boundaryNormalization
  strictHenselization := Osh
  residueEval := ev
  foliationDerivation := 0
  divisorExponent := 0
  blockPosition := 0
  monomialCoordLift := lx
  transcendentalCoordLift := lt
  towerCoordLift := ly
  block := 0
  connectionCoeff := 0

def exponentHead {r' e' : ℕ} (a : Fin (r' + e') → ℤ) : Fin r' → ℤ := fun i => a (Fin.castAdd e' i)

def exponentExtendZero {r' e' : ℕ} (b : Fin r' → ℤ) : Fin (r' + e') → ℤ := Fin.append b 0

theorem exponentHead_exponentExtendZero {r' e' : ℕ} (b : Fin r' → ℤ) : exponentHead (e' := e') (exponentExtendZero b) = b := by
  funext i; simp [exponentHead, exponentExtendZero, Fin.append_left]

theorem exponentHead_sub {r' e' : ℕ} (a b : Fin (r' + e') → ℤ) : exponentHead (a - b) = exponentHead a - exponentHead b := rfl

theorem fin_append_of_lt {r' e' : ℕ} (u : Fin r' → E) (v : Fin e' → E) (i : Fin (r' + e')) (h : (i : ℕ) < r') :
    Fin.append u v i = u ⟨i, h⟩ := by
  rw [show Fin.append u v i = Fin.append u v (Fin.castAdd e' ⟨i, h⟩) from congrArg _ (Fin.ext rfl),
    Fin.append_left]

section Monom

variable (D : UniformizationData k Ω E) (F : MonomialFrame D.residueField) (T : BlockTower Ω) (nz : ℕ) (z : Fin nz → Ω) (T' : BlockTower Ω)
  (e' : ℕ) (nl : Fin e' → E) (Osh : Subalgebra k E) (ev : E → Ω) (lx : Fin F.valueRank → E) (lt : Fin F.residueTrdeg → E)
  (ly : T'.Index → E)

theorem boundaryMonomial_settingOfData (a : Fin (D.numBoundary + e') → ℤ) :
    boundaryMonomial (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) a = Slicing.laurentMonomial D.n (exponentHead a) := by
  unfold boundaryMonomial Slicing.laurentMonomial exponentHead
  show (∏ i : Fin (D.numBoundary + e'), if (i : ℕ) < D.numBoundary then Fin.append D.n nl i ^ a i else 1) = _
  rw [Fin.prod_univ_add]
  have h2 : (∏ j : Fin e', if ((Fin.natAdd D.numBoundary j : Fin (D.numBoundary + e')) : ℕ) < D.numBoundary then
      Fin.append D.n nl (Fin.natAdd D.numBoundary j) ^ a (Fin.natAdd D.numBoundary j) else 1) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [if_neg]; simp
  rw [h2, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (by simp), Fin.append_left]

theorem isHomog_settingOfData_n {bl : Fin e' → Fin D.numBoundary → ℤ} (hhom : ∀ l, Slicing.IsHomogeneousOfDegree D (bl l) (nl l)) :
    ∀ l, ∃ a, GradedData.IsHomogeneousOfDegree (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) a ((settingOfData D F T nz z T' e' nl Osh ev lx lt ly).regularParams l) := by
  show ∀ l : Fin (D.numBoundary + e'), ∃ a : Fin (D.numBoundary + e') → ℤ, ∃ c ∈ D.K,
    Fin.append D.n nl l = c * boundaryMonomial (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) a
  intro l
  refine Fin.addCases (fun i => ?_) (fun j => ?_) l
  · refine ⟨exponentExtendZero (Pi.single i 1), 1, D.K.one_mem, ?_⟩
    rw [boundaryMonomial_settingOfData, exponentHead_exponentExtendZero, one_mul, Fin.append_left]
    have := laurentMonomial_nsmul_single D.n i 1
    rw [one_smul, pow_one] at this
    exact this.symm
  · obtain ⟨k₀, hk₀, he⟩ := hhom j
    refine ⟨exponentExtendZero (bl j), k₀, hk₀, ?_⟩
    rw [boundaryMonomial_settingOfData, exponentHead_exponentExtendZero, Fin.append_right]
    exact he

theorem kummerIndependent_settingOfData
    (hg2 : ∀ (s : Finset (Fin D.numBoundary → ℤ)) (c : (Fin D.numBoundary → ℤ) → E), (∀ a ∈ s, c a ∈ D.K) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Slicing.laurentMonomial D.n (a - b) ∉ D.K) → ∑ a ∈ s, c a * Slicing.laurentMonomial D.n a = 0 → ∀ a ∈ s, c a = 0) :
    ∀ (s : Finset (Fin (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).dim → ℤ)) (c : (Fin (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).dim → ℤ) → E),
      (∀ a ∈ s, c a ∈ (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).functionField) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → boundaryMonomial (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) (a - b) ∉ (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).functionField) →
      ∑ a ∈ s, c a * boundaryMonomial (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) a = 0 → ∀ a ∈ s, c a = 0 := by
  show ∀ (s : Finset (Fin (D.numBoundary + e') → ℤ)) (c : (Fin (D.numBoundary + e') → ℤ) → E), (∀ a ∈ s, c a ∈ D.K) →
      (∀ a ∈ s, ∀ b ∈ s, a ≠ b → boundaryMonomial (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) (a - b) ∉ D.K) →
      ∑ a ∈ s, c a * boundaryMonomial (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) a = 0 → ∀ a ∈ s, c a = 0
  intro s c hc hpair hsum a ha
  simp only [boundaryMonomial_settingOfData] at hpair hsum
  have hinj : Set.InjOn exponentHead (s : Set (Fin (D.numBoundary + e') → ℤ)) := by
    intro a ha b hb hab
    by_contra hne
    apply hpair a ha b hb hne
    rw [exponentHead_sub, hab, sub_self]
    unfold Slicing.laurentMonomial; simp
  set c' : (Fin D.numBoundary → ℤ) → E := fun b => c (Function.invFunOn exponentHead (s : Set _) b) with hc'
  have hc'a : ∀ a ∈ s, c' (exponentHead a) = c a := by
    intro a ha
    show c (Function.invFunOn exponentHead (s : Set _) (exponentHead a)) = c a
    congr 1
    exact hinj (Function.invFunOn_mem ⟨a, ha, rfl⟩) ha (Function.invFunOn_eq ⟨a, ha, rfl⟩)
  have key := hg2 (s.image exponentHead) c' ?_ ?_ ?_ (exponentHead a) (Finset.mem_image_of_mem _ ha)
  · rw [hc'a a ha] at key; exact key
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [hc'a a ha]; exact hc a ha
  · intro b hb b' hb' hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hb'
    have hne' : a ≠ a' := fun h => hne (h ▸ rfl)
    have := hpair a ha a' ha' hne'
    rwa [exponentHead_sub] at this
  · rw [Finset.sum_image hinj, ← hsum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hc'a a ha]

theorem homogeneousDecomp_settingOfData
    (hg3 : ∀ h ∈ D.boundaryNormalization, ∃ (s : Finset (Fin D.numBoundary → ℤ)) (f : (Fin D.numBoundary → ℤ) → E),
      (∀ a ∈ s, f a ∈ D.boundaryNormalization ∧ Slicing.IsHomogeneousOfDegree D a (f a)) ∧ h = ∑ a ∈ s, f a) :
    ∀ h ∈ (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).kummerNormalization,
      ∃ (s : Finset (Fin (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).dim → ℤ)) (f : (Fin (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).dim → ℤ) → E),
      (∀ a ∈ s, f a ∈ (settingOfData D F T nz z T' e' nl Osh ev lx lt ly).kummerNormalization ∧ GradedData.IsHomogeneousOfDegree (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) a (f a)) ∧
        h = ∑ a ∈ s, f a := by
  show ∀ h ∈ D.boundaryNormalization, ∃ (s : Finset (Fin (D.numBoundary + e') → ℤ)) (f : (Fin (D.numBoundary + e') → ℤ) → E),
      (∀ a ∈ s, f a ∈ D.boundaryNormalization ∧ ∃ c ∈ D.K, f a = c * boundaryMonomial (settingOfData D F T nz z T' e' nl Osh ev lx lt ly) a) ∧
        h = ∑ a ∈ s, f a
  intro h hh
  obtain ⟨s, f, hf, rfl⟩ := hg3 h hh
  have hinj : Function.Injective (exponentExtendZero (r' := D.numBoundary) (e' := e')) := fun b b' hbb => by
    have := congrArg exponentHead hbb
    rwa [exponentHead_exponentExtendZero, exponentHead_exponentExtendZero] at this
  refine ⟨s.image exponentExtendZero, fun a => f (exponentHead a), ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    dsimp only
    rw [exponentHead_exponentExtendZero]
    obtain ⟨k₀, hk₀, he⟩ := (hf b hb).2
    refine ⟨(hf b hb).1, k₀, hk₀, ?_⟩
    rw [boundaryMonomial_settingOfData, exponentHead_exponentExtendZero]; exact he
  · rw [Finset.sum_image (fun b _ b' _ h => hinj h)]
    exact Finset.sum_congr rfl fun b _ => congrArg f (exponentHead_exponentExtendZero b).symm

end Monom

theorem nu_nonneg_of_norm_le_one {a : Ω} (h : ‖a‖ ≤ 1) : 0 ≤ addVal a := by
  classical
  unfold addVal
  by_cases ha : a = 0
  · rw [if_pos ha]; exact le_top
  · rw [if_neg ha]
    exact EReal.coe_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg a) h))

theorem isInMaximalIdeal_iff_eq_zero_or_inv_not_mem_O {D : UniformizationData k Ω E} {n ρ : ℕ} (hV : D.IsValidWithoutGoodOrDensity n ρ) {h : E} (hh : h ∈ D.localRing) :
    IsInMaximalIdeal D.boundaryNormalization h ↔ (h = 0 ∨ h⁻¹ ∉ D.localRing) := by
  have hhs := TowerCharts.mem_boundaryNormalization_of_mem_O hV hh
  have hK := TowerCharts.mem_K_of_mem_O hV hh
  constructor
  · rintro ⟨-, hu⟩
    by_contra hc
    push Not at hc
    exact hu ⟨hhs, hc.1, TowerCharts.mem_boundaryNormalization_of_mem_O hV hc.2⟩
  · intro hc
    refine ⟨hhs, ?_⟩
    rintro ⟨-, h0, hinv⟩
    rcases hc with hc | hc
    · exact h0 hc
    · exact hc (mem_O_of_mem_boundaryNormalization_of_mem_K hV hinv (D.K.inv_mem hK))

theorem settingExists_of_validDataHaveGradedBoundary (hGr : ValidDataHaveGradedBoundary.{u}) : ExistsSettingForData (k := k) (Ω := Ω) (E := E) := by
  classical
  intro n ρ D hchar hV _hConv F hStd T nz z T' hT e' nl bl hP
  haveI := hchar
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
  refine ⟨S, ⟨⟨hchar, hStd, hT, hB.isAlgClosed, hB.isAlgebraic, hB.K_fg, hB.A_subset_K, hB.A_fg, hB.K_eq_fractions, hB.supportPrime_isPrime,
    hOeq, isIntegrallyClosed_O hB, ?Odim, fun h hh => ?resmem, hsurj, fun a ha b hb => hevadd a (hOsh a ha) b (hOsh b hb),
    fun a ha b hb => hevmul a (hOsh a ha) b (hOsh b hb), hevalg, hzero, Nat.le_add_right _ _, hB.isWeakKummerData.1, ?Gmem,
    ?Oseq, ?nmem, ?Oreg, fun h hh => ?evOs, hle, hHens, ⟨hle, hIE⟩, hevadd, hevmul, hevalg, hevmem, hevsurj,
    fun h _ => rfl, ?lfrac, ?lres, ?wA⟩, ?nhom, ?kum, ?grd, hB.A_isIntegrallyClosed⟩, ?compat, ?setof⟩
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
    apply nu_nonneg_of_norm_le_one
    rw [hevO h (hAO ⟨h, hh⟩), sharpResidue_coe hB ⟨h, hh⟩]
    exact hB.norm_le_one _
  case nhom => exact isHomog_settingOfData_n D F T nz z T' e' nl Osh ev _ _ _ hP.isHomogeneous
  case kum => exact kummerIndependent_settingOfData D F T nz z T' e' nl Osh ev _ _ _ hg2
  case grd => exact homogeneousDecomp_settingOfData D F T nz z T' e' nl Osh ev _ _ _ hg3
  case compat =>
    refine ⟨rfl, rfl, fun _ => Iff.rfl, rfl, rfl, ?_, ?_⟩
    · intro i l hil
      have : l = Fin.castAdd e' i := Fin.ext hil.symm
      subst this
      exact (hnC i).symm
    · intro a
      show D.ρ a = ev (a : E)
      rw [hevO _ (hAO a), sharpResidue_coe hB a]
  case setof =>
    refine ⟨rfl, HEq.rfl, rfl, rfl, HEq.rfl, rfl, rfl, ?_⟩
    intro l
    show (if h : D.numBoundary + (l : ℕ) < D.numBoundary + e' then S.regularParams ⟨D.numBoundary + l, h⟩ else 0) = nl l
    rw [dif_pos (by omega)]
    exact hnR l

end Foliation.AllRanks.Local.TerminalCase
