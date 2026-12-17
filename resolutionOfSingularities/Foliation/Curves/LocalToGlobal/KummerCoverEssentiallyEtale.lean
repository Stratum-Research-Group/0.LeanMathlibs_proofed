import Foliation.Curves.LocalToGlobal.KummerFieldFiniteGalois
import Foliation.Curves.LocalToGlobal.ChartRingIndEtaleInput
import Foliation.Curves.Local.Uniformization.IntegralClosureEssEtale
import Foliation.Curves.LocalToGlobal.KummerCoverTransport

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem exists_div_of_mem_adjoin_subalgebra (P : Subalgebra k E) {z : E} (hz : z ∈ IntermediateField.adjoin k (P : Set E)) :
    ∃ a ∈ P, ∃ b ∈ P, b ≠ 0 ∧ z = a / b := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨x, hx, 1, P.one_mem, one_ne_zero, (div_one x).symm⟩
  | algebraMap x => exact ⟨algebraMap k E x, P.algebraMap_mem x, 1, P.one_mem, one_ne_zero, (div_one _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    obtain ⟨c', hc', d, hd, hd0, rfl⟩ := hy
    exact ⟨a * d + c' * b, P.add_mem (P.mul_mem ha hd) (P.mul_mem hc' hb), b * d, P.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by field_simp⟩
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    by_cases ha0 : a = 0
    · exact ⟨0, P.zero_mem, 1, P.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
    obtain ⟨c', hc', d, hd, hd0, rfl⟩ := hy
    exact ⟨a * c', P.mul_mem ha hc', b * d, P.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩

noncomputable def algebraToFractionField (P : Subalgebra k E) : Algebra P (IntermediateField.adjoin k (P : Set E)) :=
  (Subalgebra.inclusion (show P ≤ (IntermediateField.adjoin k (P : Set E)).toSubalgebra from
    fun _ hx => IntermediateField.subset_adjoin _ _ hx)).toRingHom.toAlgebra

theorem isFractionRing_adjoin (P : Subalgebra k E) [IsDomain P] :
    letI := algebraToFractionField P; IsFractionRing P (IntermediateField.adjoin k (P : Set E)) := by
  letI := algebraToFractionField P
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    refine isUnit_iff_ne_zero.2 ?_
    intro h
    apply hy0
    exact Subtype.ext (congrArg Subtype.val h : _)
  · intro z
    obtain ⟨a, ha, b, hb, hb0, e⟩ := exists_div_of_mem_adjoin_subalgebra P z.2
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))⟩), ?_⟩
    apply Subtype.ext
    show (z : E) * b = a
    rw [e]; field_simp
  · intro x y h
    refine ⟨1, ?_⟩
    have h' := congrArg Subtype.val h
    have : (x : E) = y := h'
    rw [Subtype.ext this]

theorem finiteDimensional_of_le_adjoin_algebraic (F : IntermediateField k E) (T : Set E) [Finite T] (L : IntermediateField F E)
    (hL : ∀ z ∈ L, z ∈ IntermediateField.adjoin k T) (hT : ∀ x ∈ T, IsAlgebraic F x) : FiniteDimensional F L := by
  have hfd := IntermediateField.finiteDimensional_adjoin (K := F) (S := T) (fun x hx => (hT x hx).isIntegral)
  have hle : L ≤ IntermediateField.adjoin F T := by
    intro z hz
    have h1 := hL z hz
    have h2 : IntermediateField.adjoin k T ≤ (IntermediateField.adjoin F T).restrictScalars k :=
      IntermediateField.adjoin_le_iff.2 (fun y hy =>
        (IntermediateField.mem_restrictScalars (K := k)).2 (IntermediateField.subset_adjoin F T hy))
    exact h2 h1
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

section
variable {S : StrictHenselianSetting k Ω E}

theorem mem_adjoin_union_kummerGenerators_of_mem_kummerExtension {c : TowerChart S.frame S.extendedTower} {tK : Finset E} (htK : IntermediateField.adjoin k (tK : Set E) = S.functionField)
    {z : E} (hz : z ∈ S.kummerExtension c) : z ∈ IntermediateField.adjoin k ((tK : Set E) ∪ kummerGenerators c) := by
  rw [ktil_eq_adjoin_kummerGenerators] at hz
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
  | algebraMap x =>
    have hx : (x : E) ∈ IntermediateField.adjoin k (tK : Set E) := by rw [htK]; exact x.2
    exact (IntermediateField.adjoin.mono k _ _ Set.subset_union_left) hx
  | add x y _ _ hx hy => exact add_mem hx hy
  | inv x _ hx => exact inv_mem hx
  | mul x y _ _ hx hy => exact mul_mem hx hy

end

section

variable {S : StrictHenselianSetting k Ω E}

theorem one_not_mem_Pw (hS : S.IsStandard) : (1 : E) ∉ S.positiveValuationSet := by
  intro h
  have : ‖S.residueEval 1‖ < 1 := h
  rw [ev_one_of_isStandard hS, norm_one] at this
  exact lt_irrefl _ this

theorem mem_chartPolynomialLocalization_of_mem_Co (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) {x : E} (hx : x ∈ S.chartCoords c M) :
    x ∈ S.chartPolynomialLocalization c M := by
  refine Algebra.subset_adjoin ⟨x, Algebra.subset_adjoin (Or.inr hx), 1, Subalgebra.one_mem _, one_not_mem_Pw hS,
    (div_one x).symm⟩

theorem stil_essentiallyEtale_regular_of_input (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hin : ChartRingIndEtaleOverRegularLocal S Ch)
    (hE28 : Algebra.FaithfullyFlatLocalIndEtaleOverEssentiallyEtale.{u}) (hE28n : Algebra.EssentiallyEtaleOverNormalIsNormal.{u}) (hE28r : Algebra.EssentiallyEtaleOverRegularIsRegular.{u})
    (hE29 : Algebra.UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : Algebra.UnramifiedIffLeInertiaField.{u})
    {Cq : Ω → ℝ} (hCq : S.IsCentreBoundAdmissible Cq) {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    (hμ : ∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) :
    ((S.chartInterKummer c (S.scaleExponent s0 M) : Set E) =
        localizationAt (Algebra.adjoin k {h | h ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) h}) S.positiveValuationSet ∧
      (∃ hle : S.chartPolynomialLocalization c (S.scaleExponent s0 M) ≤ S.chartInterKummer c (S.scaleExponent s0 M),
        @Algebra.EssentiallyEtale (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartInterKummer c (S.scaleExponent s0 M)) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra) ∧
      (∃ _ : IsRegularLocalRing (S.chartInterKummer c (S.scaleExponent s0 M)),
        Ideal.span {a : S.chartInterKummer c (S.scaleExponent s0 M) | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
          ∃ i, (a : E) = S.scaledParam (S.scaleExponent s0 M) i} = IsLocalRing.maximalIdeal (S.chartInterKummer c (S.scaleExponent s0 M)) ∧
        ringKrullDim (S.chartInterKummer c (S.scaleExponent s0 M)) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) ∧
      Ideal.span {a : S.chartScaledHenselization c (S.scaleExponent s0 M) | (a : E) ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧ (a : E) ∈ S.positiveValuationSet} =
        S.positiveValuationIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) ∧
      ∃ hle : S.chartInterKummer c (S.scaleExponent s0 M) ≤ S.chartScaledHenselization c (S.scaleExponent s0 M),
        @Module.FaithfullyFlat (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra.toModule) := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  obtain ⟨⟨hPdom, hPic, hPreg, hPspan, hPdim⟩, ⟨hPR, hRic, hRind⟩, ⟨hFK, hFalg⟩, hdimS⟩ :=
    hin Cq hCq c s0 M γT hCM hMB hμ
  haveI := hPdom; haveI := hPic; haveI := hPreg
  haveI : CharZero k := hS.charZero
  letI : Algebra ℚ (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) :=
    ((algebraMap k (S.chartPolynomialLocalization c (S.scaleExponent s0 M))).comp (algebraMap ℚ k)).toAlgebra
  letI := algebraToFractionField (S.chartPolynomialLocalization c (S.scaleExponent s0 M))
  haveI : IsScalarTower (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := isFractionRing_adjoin (S.chartPolynomialLocalization c (S.scaleExponent s0 M))
  obtain ⟨hH, hmax⟩ := henselRing_isHenselianLocalAt hD5 hc hM
  haveI hLR : IsLocalRing (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) := hH.toIsLocalRing
  haveI : IsIntegrallyClosed (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) := hRic
  have hR : Algebra.LocalIndEtale (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) :=
    hRind
  have hFK' : ∀ x ∈ IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E), x ∈ S.kummerExtension c := fun x hx => hFK hx

  obtain ⟨tK, htK⟩ := hS.functionField_fg
  haveI : FiniteDimensional (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E))
      (intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK') := by
    haveI : Finite (↥((tK : Set E) ∪ kummerGenerators c)) := ((Finset.finite_toSet tK).union (kummerGenerators_finite hS hc)).to_subtype
    refine finiteDimensional_of_le_adjoin_algebraic _ _ _ (fun z hz => mem_adjoin_union_kummerGenerators_of_mem_kummerExtension htK hz) (fun x hx => hFalg x ?_)
    rcases hx with hx | hx
    · exact mem_kummerExtension_of_mem_baseField c (htK ▸ IntermediateField.subset_adjoin _ _ hx)
    · exact IntermediateField.subset_adjoin _ _ hx
  have hKR : ∀ x ∈ intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK',
      ∃ a ∈ subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR,
      ∃ b ∈ subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR, b ≠ 0 ∧ x * b = a := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, e⟩ := ktil_subset_fractionSet hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hμ hx
    exact ⟨a, ha, b, hb, hb0, by rw [e]; field_simp⟩
  obtain ⟨hIC, ⟨nn, -, -, hset⟩, hEss, -, -, hReg, hmP, hmS, hFF⟩ :=
    Local.Uniformization.essentiallyEtale_inter_of_localIndEtale_of_inertiaField (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) hR
      (intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK') hKR
      hE28 hE28n hE28r hE29 hE30
  have hmemS := fun z => mem_Stil_subalgebraOver_iff (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c)
    (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK' (x := z)
  have hPS : S.chartPolynomialLocalization c (S.scaleExponent s0 M) ≤ S.chartInterKummer c (S.scaleExponent s0 M) :=
    fun x hx => ⟨hPR hx, hFK (IntermediateField.subset_adjoin _ _ hx)⟩
  have hunit : ∀ b ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), b ∉ S.positiveValuationSet → b ≠ 0 ∧ b⁻¹ ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
    fun b hb hbP => inverse_mem_henselRing_of_norm_ev_eq_one hS hL2 hD5 hc hM hb hbP
  haveI hLR' : IsLocalRing (S.chartScaledHenselization c (S.scaleExponent s0 M)) := hH.toIsLocalRing
  have hPS' : S.chartPolynomialLocalization c (S.scaleExponent s0 M) ≤ S.chartScaledHenselization c (S.scaleExponent s0 M) ⊓ ((S.kummerExtension c).restrictScalars k).toSubalgebra := hPS
  have hReg' : IsRegularLocalRing ↥(S.chartScaledHenselization c (S.scaleExponent s0 M) ⊓ ((S.kummerExtension c).restrictScalars k).toSubalgebra) :=
    isRegularLocalRing_inf_of_Stil (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c) _ hFK' hReg
  refine ⟨?_, ⟨hPS, essentiallyEtale_inf_of_Stil (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c) _ hFK' hPS hEss⟩,
    ⟨hReg', ?_, ?_⟩, ?_, ⟨inf_le_left, faithfullyFlat_inf_of_Stil (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c) _ hFK' hFF⟩⟩
  ·
    have hICS : Algebra.adjoin k {h | h ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) h} ≤
        S.chartInterKummer c (S.scaleExponent s0 M) := by
      refine Algebra.adjoin_le ?_
      rintro h ⟨hK, hI⟩
      exact ⟨hIC (Algebra.mem_integralClosureIn.2 ⟨hI, hK⟩), hK⟩
    ext z
    constructor
    · intro hz
      have hz' : z ∈ (Local.Uniformization.subalgebraInterField (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR)
          (intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK') : Set E) :=
        (hmemS z).2 hz
      rw [hset] at hz'
      obtain ⟨a, ha, b, hb, hbn, e⟩ := hz'
      have hbR : b ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := hIC hb
      have hbP : b ∉ S.positiveValuationSet := by
        intro hP
        exact hbn ⟨hb, hbR, (hmax ⟨b, hbR⟩).2 hP⟩
      have hb0 : b ≠ 0 := (hunit b hbR hbP).1
      refine Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin ?_, b, Algebra.subset_adjoin ?_, hbP, ?_⟩
      · exact ⟨(Algebra.mem_integralClosureIn.1 ha).2, (Algebra.mem_integralClosureIn.1 ha).1⟩
      · exact ⟨(Algebra.mem_integralClosureIn.1 hb).2, (Algebra.mem_integralClosureIn.1 hb).1⟩
      · rw [← e]; field_simp
    · intro hz
      refine (Algebra.adjoin_le ?_ : _ ≤ S.chartInterKummer c (S.scaleExponent s0 M)) hz
      rintro w ⟨a, ha, b, hb, hbP, rfl⟩
      have haS := hICS ha
      have hbS := hICS hb
      have hu := hunit b hbS.1 hbP
      refine ⟨?_, ?_⟩
      · rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ haS.1 hu.2
      · exact (show a / b ∈ S.kummerExtension c from div_mem haS.2 hbS.2)
  ·
    have hmP' : (IsLocalRing.maximalIdeal (S.chartPolynomialLocalization c (S.scaleExponent s0 M))).map (Subalgebra.inclusion hPS').toRingHom =
        @IsLocalRing.maximalIdeal ↥(S.chartScaledHenselization c (S.scaleExponent s0 M) ⊓ ((S.kummerExtension c).restrictScalars k).toSubalgebra) _
          hReg'.toIsLocalRing := by
      have e : (Subalgebra.inclusion hPS').toRingHom =
          (subalgebraInterFieldEquivInf (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c) _ hFK').toRingHom.comp
            (algebraMap (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (Local.Uniformization.subalgebraInterField (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR)
              (intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK'))) :=
        RingHom.ext fun p => Subtype.ext rfl
      rw [e, ← Ideal.map_map, hmP]
      exact IsLocalRing.map_ringEquiv_maximalIdeal (subalgebraInterFieldEquivInf (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR (S.kummerExtension c) _ hFK')
    show Ideal.span _ = @IsLocalRing.maximalIdeal ↥(S.chartScaledHenselization c (S.scaleExponent s0 M) ⊓ ((S.kummerExtension c).restrictScalars k).toSubalgebra) _
      hReg'.toIsLocalRing
    rw [← hmP', ← hPspan, Ideal.map_span]
    congr 1
    ext a
    constructor
    · intro ha
      have hCo : (a : E) ∈ S.chartCoords c (S.scaleExponent s0 M) := by
        rcases ha with ⟨i, hi⟩ | ⟨p, hp⟩ | ⟨i, hi⟩
        · exact Or.inl (Or.inl (Or.inr ⟨i, hi.symm⟩))
        · exact Or.inl (Or.inr ⟨p, hp.symm⟩)
        · exact Or.inr ⟨i, hi.symm⟩
      exact ⟨⟨a, mem_chartPolynomialLocalization_of_mem_Co hS c _ hCo⟩, ha, Subtype.ext rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  · rw [hdimS, hPdim]
  ·
    have hmR : S.positiveValuationIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) = IsLocalRing.maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) := by
      unfold positiveValuationIdeal
      have : {a : S.chartScaledHenselization c (S.scaleExponent s0 M) | (a : E) ∈ S.positiveValuationSet} =
          (IsLocalRing.maximalIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) : Set (S.chartScaledHenselization c (S.scaleExponent s0 M))) := by
        ext a; exact (hmax a).symm
      rw [this, Ideal.span_eq]
    rw [hmR]
    refine le_antisymm ?_ ?_
    · refine Ideal.span_le.2 ?_
      rintro a ⟨-, haP⟩
      exact (hmax a).2 haP
    · intro x hx
      have hx' : x ∈ (IsLocalRing.maximalIdeal (Local.Uniformization.subalgebraInterField (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR)
          (intermediateFieldOver (S.kummerExtension c) (IntermediateField.adjoin k (S.chartPolynomialLocalization c (S.scaleExponent s0 M) : Set E)) hFK'))).map
          (algebraMap _ (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR)) := by rw [hmS]; exact hx
      refine (Ideal.map_le_iff_le_comap.2 ?_) hx'
      intro s hs
      have hsm : (algebraMap _ (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) s) ∈
          IsLocalRing.maximalIdeal (subalgebraOver (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) hPR) := by
        rw [← hmS]; exact Ideal.mem_map_of_mem _ hs
      refine Ideal.subset_span ⟨(hmemS s.1).1 s.2, ?_⟩
      exact (hmax _).1 hsm

end

end Foliation.Curves.LocalToGlobal
