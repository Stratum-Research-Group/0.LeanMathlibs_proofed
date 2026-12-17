import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Local.IndEtale.ConjugateEmbeddingsNormal

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

section

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def MonomialClauseAt {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH]
    [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) {qA : Ideal (P.sliceAffineRing jH)} {G n' : Fin D.numBoundary → EH} {ρH : P.sliceAffineRing jH →ₐ[k] Ω}
    {Mon : Finset (P.sliceAffineRing jH)} {Pos : Finset ℝ} {Div : Finset (P.sliceAffineRing jH)} (ups : Fin D.numBoundary → EH)
    (CH₂ : RationalChart (P.sliceData jH qA G n' ρH Mon Pos Div)) : Prop :=
  (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℕ, (∀ j, 1 ≤ b j) ∧ P.sliceScaledBoundary jH (.inl i) = (w : EH) * CH₂.monomial b) ∧
  (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, ups i = (w : EH) * CH₂.laurentMonomial b) ∧
  (∀ i, ∃ w : CH₂.R, IsUnit w ∧ ∃ b : Fin CH₂.r → ℤ, P.sliceScaledBoundary jH (.inr i) = (w : EH) * CH₂.laurentMonomial b * CH₂.boundaryParam i)

def ResidueInclusionClauseAt {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH]
    [Algebra k EH] (jH : P.chart.R →ₐ[k] EH) (cmp : P.chart.R →+* ChartCompletion P.chart) (Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart))
    (uth : ChartCompletion P.chart) (epsh : ChartCompletion P.chart →+* Ω) {DH : UniformizationData k Ω EH} (CH₂ : RationalChart DH) : Prop :=
  ∀ c ∈ P.sliceCoefficientField jH, ∃ c'' ∈ CH₂.κ, ∃ h : c'' ∈ CH₂.R, ‖CH₂.toAmbient ⟨c'', h⟩ - P.slicePoint jH cmp Vh uth epsh c‖ < 1

def SliceChartEmbeddingClause : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ), P.SliceListsAdmissible jH uth epsh qA ρH ups MonH PosH e →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).StandingConventions →
  ∀ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH₂.IsOfRationalType → CH₂.IsFreeStronglyGood →
    MonomialClauseAt k Ω P jH ups CH₂ → ResidueInclusionClauseAt k Ω P jH cmp Vh uth epsh CH₂ →
      (∀ z ∈ IntermediateField.adjoin (P.sliceField jH)
          ({ζ : EH | ζ ^ P.gradingExponent = 1} ∪ Set.range (P.sliceScaledBoundary jH) ∪ Set.range n'), IsInFractionField CH₂.R z) ∧
      ∃ g : EH ≃ₐ[P.sliceField jH] EH,
        (∀ w ∈ P.sliceScaledNormalization jH, g w ∈ CH₂.R ∧ CH₂.epsExtended (g w) = P.slicePoint jH cmp Vh uth epsh w) ∧
        (∀ i, ∃ ζ : EH, ζ ^ P.gradingExponent = 1 ∧ g (n' i) = ζ * n' i) ∧
        (∀ w, IsInMaximalIdeal (P.sliceScaledNormalization jH) w → IsInMaximalIdeal CH₂.R (g w)) ∧
        (∃! ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ) ∧
        ∀ ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ →
          Function.Injective ψ ∧ ∀ w : P.sliceRing jH, CH₂.toAmbient (ψ w) = P.slicePoint jH cmp Vh uth epsh w

section Frac

variable {k Ω}
variable {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH]
  (jH : P.chart.R →ₐ[k] EH)

theorem mem_fractionIntermediateField_of_mem (S : Subalgebra k EH) {z : EH} (hz : z ∈ S) : z ∈ fractionIntermediateField S :=
  ⟨z, hz, 1, S.one_mem, one_ne_zero, by rw [div_one]⟩

theorem kummerGaloisField_le_fractionField_of_monomialClause {qA : Ideal (P.sliceAffineRing jH)} {G n' : Fin D.numBoundary → EH} {ρH : P.sliceAffineRing jH →ₐ[k] Ω}
    {Mon : Finset (P.sliceAffineRing jH)} {Pos : Finset ℝ} {Div : Finset (P.sliceAffineRing jH)} (ups : Fin D.numBoundary → EH) {m ρ' : ℕ}
    (hval : (P.sliceData jH qA G n' ρH Mon Pos Div).IsValidWithoutDensity m ρ')
    (CH₂ : RationalChart (P.sliceData jH qA G n' ρH Mon Pos Div)) (hrat : CH₂.IsOfRationalType) (h1 : MonomialClauseAt k Ω P jH ups CH₂) :
    ∀ z ∈ IntermediateField.adjoin (P.sliceField jH) ({ζ : EH | ζ ^ P.gradingExponent = 1} ∪ Set.range (P.sliceScaledBoundary jH) ∪ Set.range n'),
      IsInFractionField CH₂.R z := by
  classical
  obtain ⟨hch, hA, -, -, hS4⟩ := hrat
  set F := fractionIntermediateField CH₂.R with hF
  have hR : ∀ z ∈ CH₂.R, z ∈ F := fun z hz => mem_fractionIntermediateField_of_mem CH₂.R hz
  have hK : (P.sliceField jH) ≤ F := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hval.K_eq_fractions x hx
    exact ⟨a, hch.A_subset_R ⟨a, ha⟩, b, hch.A_subset_R ⟨b, hb⟩, hb0, rfl⟩
  have hxZ : ∀ b : Fin CH₂.r → ℤ, CH₂.laurentMonomial b ∈ F := by
    intro b
    unfold RationalChart.laurentMonomial
    exact IntermediateField.prod_mem _ fun j _ => zpow_mem (hR _ (CH₂.monomialParam j).2) _
  have hsub : ({ζ : EH | ζ ^ P.gradingExponent = 1} ∪ Set.range (P.sliceScaledBoundary jH) ∪ Set.range n') ⊆ IntermediateField.extendScalars hK := by
    rintro z ((hz | ⟨b, rfl⟩) | ⟨i, rfl⟩)
    ·
      show z ∈ F
      obtain ⟨hdvd, ζ, hζκ, hζ⟩ := hS4
      have hmp : 0 < CH₂.chartRootOrder := hA.2.1
      have hz' : z ^ CH₂.chartRootOrder = 1 := by
        obtain ⟨c, hc⟩ := hdvd
        have : CH₂.chartRootOrder = P.gradingExponent * c := hc
        rw [this, pow_mul, show z ^ P.gradingExponent = 1 from hz, one_pow]
      have : NeZero CH₂.chartRootOrder := ⟨hmp.ne'⟩
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hz'
      rw [← hi]
      exact pow_mem (hR _ (hch.isHenselizationAtOrigin.1 ζ hζκ)) _
    · show P.sliceScaledBoundary jH b ∈ F
      rcases b with i | i
      · obtain ⟨w, -, b, -, hb⟩ := h1.1 i
        rw [hb]
        exact F.mul_mem (hR _ w.2) (hR _ (by
          unfold RationalChart.monomial
          exact Subalgebra.prod_mem _ fun j _ => pow_mem (CH₂.monomialParam j).2 _))
      · obtain ⟨w, -, b, hb⟩ := h1.2.2 i
        rw [hb]
        exact F.mul_mem (F.mul_mem (hR _ w.2) (hxZ b)) (hR _ (CH₂.boundaryParam i).2)
    · show n' i ∈ F
      exact hR _ (hch.n_mem i)
  intro z hz
  have := (IntermediateField.adjoin_le_iff.mpr hsub) hz
  exact this

end Frac

section Kummer

open Polynomial

variable {K₀ L₀ : Type u} [Field K₀] [Field L₀] [Algebra K₀ L₀] [CharZero K₀] [IsAlgClosed L₀]

theorem finite_setOf_pow_eq_one {N : ℕ} (hN : 0 < N) : ({ζ : L₀ | ζ ^ N = 1} : Set L₀).Finite := by
  refine (Polynomial.nthRootsFinset N (1 : L₀)).finite_toSet.subset ?_
  intro z hz
  exact (Polynomial.mem_nthRootsFinset hN (1 : L₀)).mpr hz

theorem exists_isPrimitiveRoot_of_charZero [CharZero L₀] {N : ℕ} (hN : 0 < N) : ∃ ζ : L₀, IsPrimitiveRoot ζ N := by
  have : NeZero (N : L₀) := ⟨by exact_mod_cast hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic N L₀) (degree_cyclotomic_pos N L₀ hN).ne'
  exact ⟨ζ, (isRoot_cyclotomic_iff).mp hζ⟩

theorem kummerField_finiteDimensional_isGalois {N : ℕ} (hN : 0 < N) (T : Set L₀) (hT : T.Finite)
    (hTp : ∀ t ∈ T, ∃ a : K₀, t ^ N = algebraMap K₀ L₀ a) :
    FiniteDimensional K₀ (IntermediateField.adjoin K₀ ({ζ : L₀ | ζ ^ N = 1} ∪ T)) ∧
      IsGalois K₀ (IntermediateField.adjoin K₀ ({ζ : L₀ | ζ ^ N = 1} ∪ T)) := by
  classical
  set S : Set L₀ := {ζ : L₀ | ζ ^ N = 1} ∪ T with hS
  set L := IntermediateField.adjoin K₀ S
  have hSfin : S.Finite := (finite_setOf_pow_eq_one hN).union hT
  have hpow : ∀ s ∈ S, ∃ a : K₀, s ^ N = algebraMap K₀ L₀ a := by
    rintro s (hs | hs)
    · exact ⟨1, by rw [_root_.map_one]; exact hs⟩
    · exact hTp s hs
  have hint : ∀ s ∈ S, IsIntegral K₀ s := by
    intro s hs
    obtain ⟨a, ha⟩ := hpow s hs
    refine ⟨X ^ N - C a, monic_X_pow_sub_C a hN.ne', ?_⟩
    simp [eval₂_sub, ha]
  have : Finite S := hSfin.to_subtype
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap K₀ L₀).injective
  have hfd : FiniteDimensional K₀ L := IntermediateField.finiteDimensional_adjoin hint
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_charZero (L₀ := L₀) hN
  have hζL : ζ ∈ L := IntermediateField.subset_adjoin K₀ S (Or.inl hζ.pow_eq_one)
  have hsplit : ∀ s ∈ S, IsIntegral K₀ s ∧ ((minpoly K₀ s).map (algebraMap K₀ L)).Splits := by
    intro s hs
    refine ⟨hint s hs, ?_⟩
    obtain ⟨a, ha⟩ := hpow s hs
    have hsL : s ∈ L := IntermediateField.subset_adjoin K₀ S hs
    have hζ' : IsPrimitiveRoot (⟨ζ, hζL⟩ : L) N := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    have e : (⟨s, hsL⟩ : L) ^ N = algebraMap K₀ L a := by
      apply Subtype.ext
      simpa using ha
    have hsp : (X ^ N - C (algebraMap K₀ L a)).Splits := X_pow_sub_C_splits_of_isPrimitiveRoot hζ' e
    have hne : (X ^ N - C (algebraMap K₀ L a)) ≠ 0 := (monic_X_pow_sub_C _ hN.ne').ne_zero
    refine hsp.of_dvd hne ?_
    have : (X ^ N - C (algebraMap K₀ L a)) = (X ^ N - C a).map (algebraMap K₀ L) := by simp
    rw [this]
    refine Polynomial.map_dvd _ (minpoly.dvd K₀ s ?_)
    simp [ha]
  have hnorm : Normal K₀ L := by
    refine normal_iff.mpr fun x => ⟨IsIntegral.of_finite K₀ x, ?_⟩
    have hx := IntermediateField.splits_of_mem_adjoin K₀ L₀ hsplit x.2
    rw [IntermediateField.minpoly_eq]; exact hx
  exact ⟨hfd, IsGalois.mk⟩

end Kummer

section Generic

universe v

theorem exists_ringHom_extend_of_integral {S B Ω' : Type*} [CommRing S] [CommRing B] (i : S →+* B) (hinj : Function.Injective i)
    (hint : ∀ b : B, ∃ p : Polynomial S, p.Monic ∧ p.eval₂ i b = 0) [Field Ω'] [IsAlgClosed Ω'] (f : S →+* Ω') :
    ∃ φ : B →+* Ω', φ.comp i = f := by
  classical
  letI : Algebra S B := i.toAlgebra
  have : Algebra.IsIntegral S B := ⟨fun b => by
    obtain ⟨p, hp, he⟩ := hint b
    exact ⟨p, hp, he⟩⟩
  set p := RingHom.ker f
  have : p.IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B) (by
    intro x hx
    have : algebraMap S B x = 0 := hx
    rw [show x = 0 from hinj (by rw [show i x = algebraMap S B x from rfl, this, map_zero])]
    exact p.zero_mem)
  have := hQ
  have : Q.LiesOver p := ⟨hQp.symm⟩
  let fb : S ⧸ p →+* Ω' := Ideal.Quotient.lift p f (fun a ha => ha)
  have hfb : Function.Injective fb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  letI : Algebra (S ⧸ p) Ω' := fb.toAlgebra
  have : IsDomain (S ⧸ p) := Ideal.Quotient.isDomain p
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain Q
  have : Algebra.IsIntegral (S ⧸ p) (B ⧸ Q) := inferInstance
  have : Algebra.IsAlgebraic (S ⧸ p) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (S ⧸ p) (B ⧸ Q) := by
    rw [Module.isTorsionFree_iff_algebraMap_injective, injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : Ideal.Quotient.mk Q (algebraMap S B a) = 0 := hx
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hQp]
    exact h1
  have : Module.IsTorsionFree (S ⧸ p) Ω' := Module.isTorsionFree_iff_algebraMap_injective.mpr hfb
  let ψ : B ⧸ Q →ₐ[S ⧸ p] Ω' := IsAlgClosed.lift
  refine ⟨(ψ : B ⧸ Q →+* Ω').comp (Ideal.Quotient.mk Q), ?_⟩
  ext s
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  have h1 : Ideal.Quotient.mk Q (i s) = algebraMap (S ⧸ p) (B ⧸ Q) (Ideal.Quotient.mk p s) := rfl
  rw [h1, ψ.commutes]
  rfl

theorem exists_galois_conj_of_eq_on_base {K₀ : Type u} [Field K₀] {E₀ : Type u} [Field E₀] [Algebra K₀ E₀] [Normal K₀ E₀]
    (L : IntermediateField K₀ E₀) [FiniteDimensional K₀ L] [IsGalois K₀ L]
    (B : Type u) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra B K₀]
    [IsFractionRing B K₀] [Algebra B L] [IsScalarTower B K₀ L] (Ω' : Type v) [Field Ω']
    (φ₁ φ₂ : integralClosure B L →+* Ω') (h : ∀ b : B, φ₁ (algebraMap B _ b) = φ₂ (algebraMap B _ b)) :
    ∃ g : E₀ ≃ₐ[K₀] E₀, (∀ x : L, ∃ y : L, (y : E₀) = g x) ∧
      ∀ x y : integralClosure B L, (((y : L) : E₀)) = g ((x : L) : E₀) → φ₂ x = φ₁ y := by
  obtain ⟨σ, hσ⟩ := IndEtale.embeddingsOfIntegralClosureConjugate B K₀ L Ω' φ₁ φ₂ h
  refine ⟨σ.liftNormal E₀, fun x => ⟨σ x, ?_⟩, fun x y hxy => hσ x y ?_⟩
  · exact (AlgEquiv.liftNormal_commutes σ E₀ x).symm
  · apply Subtype.val_injective
    rw [hxy]
    exact AlgEquiv.liftNormal_commutes σ E₀ (x : L)

theorem normal_of_isAlgClosed {K₀ E₀ : Type*} [Field K₀] [Field E₀] [Algebra K₀ E₀] [IsAlgClosed E₀]
    [Algebra.IsAlgebraic K₀ E₀] : Normal K₀ E₀ :=
  normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩

theorem norm_eq_one_of_mul_eq_one {Ω' : Type*} [NormedField Ω'] {a b : Ω'} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h : a * b = 1) : ‖a‖ = 1 := by
  have h1 : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, h, norm_one]
  by_contra hne
  have hlt : ‖a‖ < 1 := lt_of_le_of_ne ha hne
  have : ‖a‖ * ‖b‖ < 1 := by
    calc ‖a‖ * ‖b‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = ‖a‖ := mul_one _
      _ < 1 := hlt
  linarith

end Generic

section GPart

def ChartRingIntegrallyClosed : Prop :=
  ∀ (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (C : RationalChart D), C.IsChart →
    ∀ z : E, IsInFractionField C.R z → IsIntegral C.R z → z ∈ C.R

def SliceChartGaloisEmbedding : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ),
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
  ∀ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH₂.IsOfRationalType →
    MonomialClauseAt k Ω P jH ups CH₂ →
      (∀ z ∈ IntermediateField.adjoin (P.sliceField jH)
          ({ζ : EH | ζ ^ P.gradingExponent = 1} ∪ Set.range (P.sliceScaledBoundary jH) ∪ Set.range n'), IsInFractionField CH₂.R z) ∧
      ∃ g : EH ≃ₐ[P.sliceField jH] EH,
        (∀ w ∈ P.sliceScaledNormalization jH, g w ∈ CH₂.R ∧ CH₂.epsExtended (g w) = P.slicePoint jH cmp Vh uth epsh w) ∧
        (∀ i, ∃ ζ : EH, ζ ^ P.gradingExponent = 1 ∧ g (n' i) = ζ * n' i) ∧
        (∀ w, IsInMaximalIdeal (P.sliceScaledNormalization jH) w → IsInMaximalIdeal CH₂.R (g w))

variable {k Ω}

theorem isIntegral_of_monic_eval₂_eq_zero {A A' T : Type*} [CommRing A] [CommRing A'] [CommRing T] [Algebra A' T]
    (i : A →+* A') (j : A →+* T) (h : ∀ a, algebraMap A' T (i a) = j a) (t : T) (p : Polynomial A)
    (hp : p.Monic) (he : p.eval₂ j t = 0) : IsIntegral A' t := by
  refine ⟨p.map i, hp.map i, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap A' T).comp i = j := RingHom.ext h
  rw [this]
  exact he

set_option maxHeartbeats 2000000 in

theorem sliceChartGaloisEmbedding_of_sliceFlow_of_sliceFoliation (hNorm : ChartRingIntegrallyClosed k Ω) (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) : SliceChartGaloisEmbedding k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hS cmp hcmp Vh hVh uth huth epsh heps qA ρH ups n' hH MonH PosH hval CH₂ hrat h1
  classical
  obtain ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩ := hP
  have h5' := h5 n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hSH hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨hadd, hmul, hone, hmpow, -, -, hfix, -, hker, -⟩, -⟩ := (h54 cmp hcmp).2 Vh hVh uth huth
  have hk : ∀ c : k, epsh (completionFlow Vh uth (cmp (algebraMap k P.chart.R c))) = algebraMap k Ω c := by
    intro c
    have e0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) = 0 := P.normalizedDerivation.map_algebraMap c
    have h0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) ∈ P.chart.R := e0 ▸ P.chart.R.zero_mem
    have hV0 : Vh (cmp (algebraMap k P.chart.R c)) = 0 := by
      rw [hVh _ h0]
      have : (⟨P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E), h0⟩ : P.chart.R) = 0 := Subtype.ext e0
      rw [this, map_zero]
    rw [hfix _ hV0, heps.1]
    exact P.chart.toAmbient.commutes c
  let f := twistedEvalAlgHom P cmp Vh uth epsh hadd hmul hone hk
  have hf : ∀ z, jH z = 0 → f z = 0 := by
    intro z hz
    rw [twistedEvalAlgHom_apply, (hker z).mpr ((hS.2.1 z).mp hz), map_zero]
  let ρR := sliceEval P jH f hf
  have hρR : ∀ (z : P.chart.R) (w : EH) (hw : w ∈ jH.range), jH z = w → ρR ⟨w, hw⟩ = f z := by
    intro z w hw hz
    subst hz
    exact sliceEval_apply P jH f hf z hw
  have hP' : P.IsAdmissible n ρ := ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩
  obtain ⟨⟨-, hOdec, hOK, hOloc, hOint, -, -, -, -, hOz, hAfg, hAn, ⟨M, hMp, hMiff, hOH⟩, hIE, hHO⟩, -⟩ :=
    (h6 n ρ E D P hP' hGG).2 EH jH hS

  have hepsH : ∀ (w : EH) (hw : w ∈ jH.range), P.slicePoint jH cmp Vh uth epsh w = ρR ⟨w, hw⟩ := by
    intro w hw
    have hex : ∃ z : P.chart.R, jH z = w := hw
    simp only [SliceChoices.slicePoint, dif_pos hex]
    rw [hρR _ w hw hex.choose_spec]
    rfl
  have hρle : ∀ x : jH.range, ‖ρR x‖ ≤ 1 := by
    intro x
    obtain ⟨z, hz⟩ := x.2
    have e : ρR x = f z := hρR z x x.2 hz
    rw [e, twistedEvalAlgHom_apply]
    exact norm_epsh_le_one P hSH.isOfRationalType.1 cmp hcmp epsh heps _
  have hAO : ∀ a : P.sliceAffineRing jH, (a : EH) ∈ P.sliceBaseRing jH := fun a => by rw [hOH]; exact mem_localizationAt_of_mem _ hMp a
  have hOR : ∀ w ∈ P.sliceBaseRing jH, w ∈ jH.range := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Subalgebra.mem_map.mp hw
    exact ⟨z, rfl⟩
  have hShR : ∀ w ∈ P.sliceScaledNormalization jH, w ∈ jH.range := by
    intro w hw
    obtain ⟨z, _, rfl⟩ := Subalgebra.mem_map.mp hw
    exact ⟨z, rfl⟩
  have hAR : ∀ a : P.sliceAffineRing jH, (a : EH) ∈ jH.range := fun a => hOR _ (hAO a)
  have hρH : ∀ a : P.sliceAffineRing jH, ρH a = ρR ⟨a, hAR a⟩ := by
    intro a
    obtain ⟨z, hz, he⟩ := hH.2.2.1 a
    rw [← he, hρR z _ (hAR a) hz]
    rfl
  obtain ⟨hch, hA, hrB, hrQ, hS4⟩ := hrat
  have hrat_rest : CH₂.CoordinateCondition ∧ CH₂.QuotientCondition := ⟨hrB, hrQ⟩
  have hepsA : ∀ a : P.sliceAffineRing jH, CH₂.toAmbient ⟨a, hch.A_subset_R a⟩ = ρH a := fun a => hch.toAmbient_A a (hch.A_subset_R a)
  have hOKs : P.sliceBaseRing jH ≤ (P.sliceField jH).toSubalgebra := fun w hw => IntermediateField.subset_adjoin k _ hw

  have hOR' : P.sliceBaseRing jH ≤ CH₂.R := by
    rw [hOH]
    apply Algebra.adjoin_le
    rintro _ ⟨a, b, hb, rfl⟩
    have hbu : IsUnitIn (P.sliceBaseRing jH) b := by
      by_contra h
      exact hb ((hMiff b).mpr ⟨hAO b, h⟩)
    obtain ⟨-, hb0, hbinv⟩ := hbu
    have hbR : (b : EH) ∈ jH.range := hAR b
    have hbiR : (b : EH)⁻¹ ∈ jH.range := hOR _ hbinv
    have hmul1 : ρR ⟨b, hbR⟩ * ρR ⟨(b : EH)⁻¹, hbiR⟩ = 1 := by
      rw [← map_mul]
      have : (⟨b, hbR⟩ : jH.range) * ⟨(b : EH)⁻¹, hbiR⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hb0)
      rw [this, map_one]
    have hn1 : ‖CH₂.toAmbient ⟨b, hch.A_subset_R b⟩‖ = 1 := by
      rw [hepsA, hρH]
      exact norm_eq_one_of_mul_eq_one (hρle _) (hρle _) hmul1
    have hunit : IsUnit (⟨b, hch.A_subset_R b⟩ : CH₂.R) := by
      by_contra hnu
      have := (hch.not_isUnit_iff_norm_toAmbient_lt_one _).mp hnu
      rw [hn1] at this
      exact lt_irrefl _ this
    obtain ⟨u, hu⟩ := hunit
    have hinv : (b : EH)⁻¹ = ((u⁻¹ : CH₂.Rˣ) : CH₂.R) := by
      have h2 : ((u : CH₂.R) : EH) * ((u⁻¹ : CH₂.Rˣ) : CH₂.R) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [hu] at h2
      exact (eq_inv_of_mul_eq_one_right h2).symm
    show (a : EH) / b ∈ CH₂.R
    rw [div_eq_mul_inv, hinv]
    exact CH₂.R.mul_mem (hch.A_subset_R a) (Subtype.mem _)

  have hzpow : ∀ b, P.sliceScaledBoundary jH b ^ P.gradingExponent ∈ P.sliceBaseRing jH := by
    intro b
    obtain ⟨-, hNM, -, -, hKiff, -, -, hRSP, hOsh, -⟩ := hR1
    obtain ⟨-, fb, hfb, -⟩ := hRSP
    obtain ⟨hle, -⟩ := hR1R.2.2.1
    have hzO : scaledBoundary P.chart P.boundaryScale b ∈ scaledBoundaryNormalization P.chart P.boundaryScale := hfb b ▸ (fb b).2
    have hzR : scaledBoundary P.chart P.boundaryScale b ∈ P.chart.R := hle hzO
    have hpow : scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent ∈ chartIntersectBase P.chart := by
      apply (hOsh _).mp
      refine ⟨pow_mem hzO _, ?_⟩
      rw [← laurentMonomial_nsmul_single]
      exact (hKiff _).mpr (hNM _)
    have e : P.sliceScaledBoundary jH b ^ P.gradingExponent = jH ⟨scaledBoundary P.chart P.boundaryScale b ^ P.gradingExponent, pow_mem hzR _⟩ := by
      simp only [SliceChoices.sliceScaledBoundary, SliceChoices.sliceMapExtendByZero, dif_pos hzR]
      rw [← map_pow]
      rfl
    rw [e]
    exact Subalgebra.mem_map.mpr ⟨_, hpow, rfl⟩
  have hlocK : ∀ x ∈ localizationAt (P.sliceAffineRing jH) qA, x ∈ P.sliceField jH := by
    intro x hx
    have : localizationAt (P.sliceAffineRing jH) qA ≤ (P.sliceField jH).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ ⟨a, b, -, rfl⟩
      exact (P.sliceField jH).div_mem a.2.2 b.2.2
    exact this hx
  have hnpow : ∀ i, n' i ^ P.gradingExponent ∈ P.sliceField jH := by
    intro i
    rw [hH.2.2.2.1 i, mul_pow]
    exact (P.sliceField jH).mul_mem (hlocK _ (hH.2.2.2.2 i).1) (hOKs (hzpow _))

  have : IsAlgClosed EH := hS.1
  have : CharZero (P.sliceField jH) := charZero_of_injective_algebraMap (algebraMap k (P.sliceField jH)).injective
  set Sg : Set EH := {ζ : EH | ζ ^ P.gradingExponent = 1} ∪ Set.range (P.sliceScaledBoundary jH) ∪ Set.range n' with hSg
  set L := IntermediateField.adjoin (P.sliceField jH) Sg with hL
  have hN1 : 0 < P.gradingExponent := hR1.1
  obtain ⟨hfd, hgal⟩ := kummerField_finiteDimensional_isGalois (K₀ := P.sliceField jH) (L₀ := EH) hN1 (Set.range (P.sliceScaledBoundary jH) ∪ Set.range n')
    ((Set.finite_range _).union (Set.finite_range _)) (by
      rintro t (⟨b, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨⟨_, hOKs (hzpow b)⟩, rfl⟩
      · exact ⟨⟨_, hnpow i⟩, rfl⟩)
  rw [← Set.union_assoc] at hfd hgal

  let iOK : P.sliceBaseRing jH →+* P.sliceField jH :=
    { toFun := fun x => ⟨x, hOKs x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra (P.sliceBaseRing jH) (P.sliceField jH) := iOK.toAlgebra
  have hKfrac : P.sliceField jH ≤ fractionIntermediateField (P.sliceBaseRing jH) := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro w hw
    exact mem_fractionIntermediateField_of_mem _ hw
  have : IsFractionRing (P.sliceBaseRing jH) (P.sliceField jH) := by
    rw [IsFractionRing, isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · have hy0 : (y : P.sliceBaseRing jH) ≠ 0 := nonZeroDivisors.ne_zero y.2
      refine isUnit_iff_ne_zero.mpr fun h => hy0 ?_
      apply Subtype.ext
      have := congrArg Subtype.val h
      exact this
    · obtain ⟨a, ha, b, hb, hb0, he⟩ := hKfrac z.2
      refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero fun h => hb0 (congrArg Subtype.val h)⟩), ?_⟩
      apply Subtype.ext
      show (z : EH) * b = a
      rw [he, div_mul_cancel₀ _ hb0]
    · refine ⟨1, ?_⟩
      have h2 : ((algebraMap (P.sliceBaseRing jH) (P.sliceField jH) x : P.sliceField jH) : EH) = ((algebraMap (P.sliceBaseRing jH) (P.sliceField jH) y : P.sliceField jH) : EH) :=
        congrArg Subtype.val hxy
      have : (x : EH) = y := h2
      rw [Subtype.ext this]
  have : IsNoetherianRing (P.sliceBaseRing jH) := by
    have h := isNoetherianRing_localizationAt (P.sliceAffineRing jH) M hMp hAfg
    rw [hOH]
    exact h
  have : IsIntegrallyClosed (P.sliceBaseRing jH) := hOint
  letI : Algebra (P.sliceBaseRing jH) L := ((algebraMap (P.sliceField jH) L).comp iOK).toAlgebra
  have : IsScalarTower (P.sliceBaseRing jH) (P.sliceField jH) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (P.sliceField jH) EH := hS.2.2
  have : Normal (P.sliceField jH) EH := normal_of_isAlgClosed

  have hfr := kummerGaloisField_le_fractionField_of_monomialClause P jH ups hval CH₂ ⟨hch, hA, hrat_rest.1, hrat_rest.2, hS4⟩ h1
  let B' := integralClosure (P.sliceBaseRing jH) L
  let iOR : P.sliceBaseRing jH →+* CH₂.R :=
    { toFun := fun x => ⟨x, hOR' x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hmemR : ∀ x : B', ((x : L) : EH) ∈ CH₂.R := by
    intro x
    apply hNorm EH _ CH₂ hch
    · exact hfr _ (x : L).2
    · obtain ⟨p, hp, he⟩ := integralClosure.isIntegral x
      refine isIntegral_of_monic_eval₂_eq_zero iOR (L.val.toRingHom.comp ((algebraMap (P.sliceBaseRing jH) L))) (fun a => rfl) _ p hp ?_
      have h3 := Polynomial.hom_eval₂ p (algebraMap (P.sliceBaseRing jH) B') ((L.val.toRingHom).comp B'.val.toRingHom) x
      rw [he, map_zero] at h3
      rw [h3]
      rfl
  let toR' : B' →+* CH₂.R :=
    { toFun := fun x => ⟨((x : L) : EH), hmemR x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let φ₁ : B' →+* Ω := CH₂.toAmbient.toRingHom.comp toR'

  have hint1 : ∀ w ∈ P.sliceScaledNormalization jH, ∃ p : Polynomial (P.sliceBaseRing jH), p.Monic ∧ p.eval₂ (P.sliceBaseRing jH).val.toRingHom w = 0 := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hw
    have hzi : IsIntegral (chartIntersectBase P.chart) (z : E) := hz.1
    obtain ⟨p, hp, he⟩ := hzi
    have hO1R : ∀ c : chartIntersectBase P.chart, (c : E) ∈ P.chart.R := fun c => c.2.1
    let iO1R : chartIntersectBase P.chart →+* P.chart.R :=
      { toFun := fun c => ⟨c, hO1R c⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
        map_add' := fun _ _ => rfl }
    let θ : chartIntersectBase P.chart →+* P.sliceBaseRing jH := (jH.toRingHom.comp iO1R).codRestrict (P.sliceBaseRing jH)
      (fun c => Subalgebra.mem_map.mpr ⟨⟨c, hO1R c⟩, c.2, rfl⟩)
    refine ⟨p.map θ, hp.map θ, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (P.sliceBaseRing jH).val.toRingHom.comp θ = jH.toRingHom.comp iO1R := rfl
    have e2 : Polynomial.eval₂ iO1R z p = 0 := by
      apply Subtype.val_injective
      have h3 := Polynomial.hom_eval₂ p iO1R P.chart.R.val.toRingHom z
      rw [show P.chart.R.val.toRingHom (Polynomial.eval₂ iO1R z p) = ((Polynomial.eval₂ iO1R z p : P.chart.R) : E) from rfl]
        at h3
      rw [h3]
      exact he
    rw [e1]
    have h4 := Polynomial.hom_eval₂ p iO1R jH.toRingHom z
    rw [e2, map_zero] at h4
    exact h4.symm
  have hOshL : ∀ w ∈ P.sliceScaledNormalization jH, w ∈ L := by
    intro w hw
    refine IntermediateField.adjoin_le_iff.mpr (fun x hx => IntermediateField.subset_adjoin _ _ ?_) (hOz w hw)
    exact Or.inl (Or.inr hx)
  have hintL : ∀ (w : EH) (hw : w ∈ P.sliceScaledNormalization jH), IsIntegral (P.sliceBaseRing jH) (⟨w, hOshL w hw⟩ : L) := by
    intro w hw
    obtain ⟨p, hp, he⟩ := hint1 w hw
    refine ⟨p, hp, Subtype.val_injective ?_⟩
    have h3 := Polynomial.hom_eval₂ p (algebraMap (P.sliceBaseRing jH) L) L.val.toRingHom ⟨w, hOshL w hw⟩
    rw [show L.val.toRingHom (Polynomial.eval₂ (algebraMap (P.sliceBaseRing jH) L) ⟨w, hOshL w hw⟩ p) =
      ((Polynomial.eval₂ (algebraMap (P.sliceBaseRing jH) L) ⟨w, hOshL w hw⟩ p : L) : EH) from rfl] at h3
    rw [h3]
    exact he
  let ι : P.sliceScaledNormalization jH →+* B' :=
    { toFun := fun w => ⟨⟨w, hOshL w w.2⟩, hintL w w.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hιinj : Function.Injective ι := fun a b h => Subtype.ext (congrArg (fun x : B' => ((x : L) : EH)) h)
  have hOOs : ∀ w ∈ P.sliceBaseRing jH, w ∈ P.sliceScaledNormalization jH := fun w hw => ((hOK w).mpr hw).1
  let iOS : P.sliceBaseRing jH →+* P.sliceScaledNormalization jH :=
    { toFun := fun x => ⟨x, hOOs x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have hιOS : ι.comp iOS = algebraMap (P.sliceBaseRing jH) B' := by
    ext b
    rfl
  have hintι : ∀ x : B', ∃ p : Polynomial (P.sliceScaledNormalization jH), p.Monic ∧ p.eval₂ ι x = 0 := by
    intro x
    obtain ⟨p, hp, he⟩ := integralClosure.isIntegral x
    refine ⟨p.map iOS, hp.map iOS, ?_⟩
    rw [Polynomial.eval₂_map, hιOS]
    exact he
  let iSR : P.sliceScaledNormalization jH →+* jH.range :=
    { toFun := fun x => ⟨x, hShR x x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let epsOsh : P.sliceScaledNormalization jH →+* Ω := ρR.toRingHom.comp iSR
  have : IsAlgClosed Ω := hval.algClosedΩ
  obtain ⟨φ₂, hφ₂⟩ := exists_ringHom_extend_of_integral ι hιinj hintι epsOsh
  have hφ₂' : ∀ w : P.sliceScaledNormalization jH, φ₂ (ι w) = ρR ⟨w, hShR w w.2⟩ := fun w => congrArg (fun F => F w) hφ₂

  have eqOH : ∀ (w : EH) (hw : w ∈ P.sliceBaseRing jH), CH₂.toAmbient ⟨w, hOR' hw⟩ = ρR ⟨w, hOR w hw⟩ := by
    intro w hw
    have hw' : w ∈ localizationAt (P.sliceAffineRing jH) M := hOH ▸ hw
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff (P.sliceAffineRing jH) M hMp _).mp hw'
    have hbu : IsUnitIn (P.sliceBaseRing jH) b := by
      by_contra h
      exact hb ((hMiff b).mpr ⟨hAO b, h⟩)
    obtain ⟨-, hb0, hbinv⟩ := hbu
    have hmul1 : ρR ⟨b, hAR b⟩ * ρR ⟨(b : EH)⁻¹, hOR _ hbinv⟩ = 1 := by
      rw [← map_mul]
      have : (⟨b, hAR b⟩ : jH.range) * ⟨(b : EH)⁻¹, hOR _ hbinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hb0)
      rw [this, map_one]
    have hρb : ρR ⟨b, hAR b⟩ ≠ 0 := left_ne_zero_of_mul_eq_one hmul1
    have e1 : CH₂.toAmbient ⟨(a : EH) / b, hOR' hw⟩ * CH₂.toAmbient ⟨b, hch.A_subset_R b⟩ = CH₂.toAmbient ⟨a, hch.A_subset_R a⟩ := by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (div_mul_cancel₀ _ hb0)
    have e2 : ρR ⟨(a : EH) / b, hOR _ hw⟩ * ρR ⟨b, hAR b⟩ = ρR ⟨a, hAR a⟩ := by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (div_mul_cancel₀ _ hb0)
    rw [hepsA, hρH] at e1
    rw [hepsA, hρH] at e1
    rw [← e2] at e1
    exact mul_right_cancel₀ hρb e1
  have hagree : ∀ b : P.sliceBaseRing jH, φ₁ (algebraMap (P.sliceBaseRing jH) B' b) = φ₂ (algebraMap (P.sliceBaseRing jH) B' b) := by
    intro b
    rw [← hιOS]
    show CH₂.toAmbient.toRingHom (toR' (ι (iOS b))) = φ₂ (ι (iOS b))
    rw [hφ₂']
    exact eqOH b b.2
  obtain ⟨g, hgL, hg⟩ := exists_galois_conj_of_eq_on_base L (P.sliceBaseRing jH) Ω φ₁ φ₂ hagree

  have hgfix : ∀ b : P.sliceBaseRing jH, g (b : EH) = b := fun b => g.commutes ⟨b, hOKs b.2⟩
  have hg_int : ∀ w ∈ P.sliceScaledNormalization jH, ∃ p : Polynomial (P.sliceBaseRing jH), p.Monic ∧ p.eval₂ (P.sliceBaseRing jH).val.toRingHom (g w) = 0 := by
    intro w hw
    obtain ⟨p, hp, he⟩ := hint1 w hw
    refine ⟨p, hp, ?_⟩
    have h3 := Polynomial.hom_eval₂ p (P.sliceBaseRing jH).val.toRingHom g.toRingHom w
    have e : g.toRingHom.comp (P.sliceBaseRing jH).val.toRingHom = (P.sliceBaseRing jH).val.toRingHom := by
      ext b
      exact hgfix b
    rw [e, he, map_zero] at h3
    exact h3.symm

  have hi : ∀ w ∈ P.sliceScaledNormalization jH, g w ∈ CH₂.R ∧ CH₂.epsExtended (g w) = P.slicePoint jH cmp Vh uth epsh w := by
    intro w hw
    obtain ⟨y0, hy0⟩ := hgL ⟨w, hOshL w hw⟩
    have hy0' : (y0 : EH) = g w := hy0
    have hyint : IsIntegral (P.sliceBaseRing jH) y0 := by
      obtain ⟨p, hp, he⟩ := hg_int w hw
      refine ⟨p, hp, Subtype.val_injective ?_⟩
      have h3 := Polynomial.hom_eval₂ p (algebraMap (P.sliceBaseRing jH) L) L.val.toRingHom y0
      rw [show L.val.toRingHom (Polynomial.eval₂ (algebraMap (P.sliceBaseRing jH) L) y0 p) =
        ((Polynomial.eval₂ (algebraMap (P.sliceBaseRing jH) L) y0 p : L) : EH) from rfl] at h3
      rw [h3]
      rw [show L.val.toRingHom y0 = g w from hy0']
      exact he
    let y : B' := ⟨y0, hyint⟩
    have hgy := hg (ι ⟨w, hw⟩) y hy0'
    rw [hφ₂'] at hgy
    have hmem : g w ∈ CH₂.R := hy0' ▸ hmemR y
    refine ⟨hmem, ?_⟩
    simp only [RationalChart.epsExtended, dif_pos hmem]
    rw [hepsH w (hShR w hw), hgy]
    show CH₂.toAmbient ⟨g w, hmem⟩ = CH₂.toAmbient ⟨((y : L) : EH), hmemR y⟩
    congr 1
    exact Subtype.ext hy0'.symm

  have hii : ∀ i, ∃ ζ : EH, ζ ^ P.gradingExponent = 1 ∧ g (n' i) = ζ * n' i := by
    intro i
    have hfix : g (n' i ^ P.gradingExponent) = n' i ^ P.gradingExponent := g.commutes ⟨_, hnpow i⟩
    by_cases h0 : n' i = 0
    · exact ⟨1, one_pow _, by rw [h0, map_zero, mul_zero]⟩
    · refine ⟨g (n' i) / n' i, ?_, by rw [div_mul_cancel₀ _ h0]⟩
      rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ h0)]

  obtain ⟨-, hHL, hvm, hspan, -⟩ := hSH.isOfRationalType.1.isHenselizationAtOrigin
  letI := hHL
  have hsmall : ∀ f ∈ chartCompletionMaxIdeal P.chart, ‖epsh f‖ < 1 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [← hcmp.2 v, heps.1]
      have hnu : ¬ IsUnit (P.chart.vars v) := fun hu => (IsLocalRing.mem_maximalIdeal (P.chart.vars v)).mp (hvm v) hu
      exact (hSH.isOfRationalType.1.not_isUnit_iff_norm_toAmbient_lt_one _).mp hnu
    | zero => rw [map_zero, norm_zero]; exact one_pos
    | add x y _ _ hx hy =>
      rw [map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      calc ‖epsh a‖ * ‖epsh x‖ ≤ 1 * ‖epsh x‖ :=
            mul_le_mul_of_nonneg_right (norm_epsh_le_one P hSH.isOfRationalType.1 cmp hcmp epsh heps a) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hx
  have hcmpm : ∀ z : P.chart.R, z ∈ maximalIdeal P.chart.R → cmp z ∈ chartCompletionMaxIdeal P.chart := by
    intro z hz
    rw [← hspan] at hz
    refine Submodule.span_induction (p := fun x _ => cmp x ∈ chartCompletionMaxIdeal P.chart) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨v, rfl⟩
      rw [hcmp.2 v]
      exact Ideal.subset_span ⟨v, rfl⟩
    · rw [map_zero]; exact (chartCompletionMaxIdeal P.chart).zero_mem
    · intro x y _ _ hx hy
      rw [map_add]; exact (chartCompletionMaxIdeal P.chart).add_mem hx hy
    · intro a x _ hx
      rw [smul_eq_mul, map_mul]; exact (chartCompletionMaxIdeal P.chart).mul_mem_left _ hx
  obtain ⟨hSRle, hLIE⟩ := hIE
  letI : Algebra (P.sliceScaledNormalization jH) (P.sliceRing jH) := (Subalgebra.inclusion hSRle).toRingHom.toAlgebra
  have hlocSR : IsLocalHom (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH)) := hLIE.1
  have heps_loc : ∀ (w : EH) (hw : w ∈ P.sliceScaledNormalization jH), ¬ IsUnitIn (P.sliceScaledNormalization jH) w → ‖ρR ⟨w, hShR w hw⟩‖ < 1 := by
    intro w hw hnu
    obtain ⟨z, -, hzw⟩ := Subalgebra.mem_map.mp hw
    have hzm : z ∈ maximalIdeal P.chart.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hzu
      apply hnu
      have hu : IsUnit (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) ⟨w, hw⟩) := by
        have e : algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) ⟨w, hw⟩ = jH.rangeRestrict z :=
          Subtype.ext hzw.symm
        rw [e]
        exact hzu.map _
      have hu' := isUnit_of_map_unit (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH)) _ hu
      obtain ⟨u, hu2⟩ := hu'
      refine ⟨hw, ?_, ?_⟩
      · intro h0
        have : ((u : P.sliceScaledNormalization jH) : EH) = 0 := by rw [hu2]; exact h0
        exact u.ne_zero (Subtype.ext this)
      · have h2 : ((u : P.sliceScaledNormalization jH) : EH) * ((u⁻¹ : (P.sliceScaledNormalization jH)ˣ) : P.sliceScaledNormalization jH) = 1 := by
          rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
        rw [hu2] at h2
        rw [(eq_inv_of_mul_eq_one_right h2).symm]
        exact Subtype.mem _
    have e : ρR ⟨w, hShR w hw⟩ = f z := hρR z w _ hzw
    rw [e, twistedEvalAlgHom_apply]
    exact hsmall _ (by simpa using hmpow 1 (cmp z) (by simpa using hcmpm z hzm))

  have hiii : ∀ w, IsInMaximalIdeal (P.sliceScaledNormalization jH) w → IsInMaximalIdeal CH₂.R (g w) := by
    rintro w ⟨hw, hnu⟩
    refine ⟨(hi w hw).1, ?_⟩
    rintro ⟨hgR, hg0, hginv⟩
    have h1' : CH₂.toAmbient ⟨g w, hgR⟩ * CH₂.toAmbient ⟨(g w)⁻¹, hginv⟩ = 1 := by
      rw [← map_mul]
      have : (⟨g w, hgR⟩ : CH₂.R) * ⟨(g w)⁻¹, hginv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hg0)
      rw [this, map_one]
    have hn1 := norm_eq_one_of_mul_eq_one (hch.norm_toAmbient_le_one _) (hch.norm_toAmbient_le_one _) h1'
    have h2 := (hi w hw).2
    simp only [RationalChart.epsExtended, dif_pos hgR] at h2
    rw [h2, hepsH w (hShR w hw)] at hn1
    have := heps_loc w hw hnu
    rw [hn1] at this
    exact lt_irrefl _ this
  exact ⟨hfr, g, hi, hii, hiii⟩

end GPart

section PsiPart

def SliceChartLiftingClause : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ),
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
  ∀ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH₂.IsOfRationalType →
    ResidueInclusionClauseAt k Ω P jH cmp Vh uth epsh CH₂ →
  ∀ g : EH ≃ₐ[P.sliceField jH] EH,
    (∀ w ∈ P.sliceScaledNormalization jH, g w ∈ CH₂.R ∧ CH₂.epsExtended (g w) = P.slicePoint jH cmp Vh uth epsh w) →
    (∀ w, IsInMaximalIdeal (P.sliceScaledNormalization jH) w → IsInMaximalIdeal CH₂.R (g w)) →
      (∃! ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ) ∧
      ∀ ψ : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ →
        Function.Injective ψ ∧ ∀ w : P.sliceRing jH, CH₂.toAmbient (ψ w) = P.slicePoint jH cmp Vh uth epsh w

def IndEtaleLifting : Prop :=
  ∀ (S T B : Type u) [CommRing S] [IsLocalRing S] [CommRing T] [IsLocalRing T] [CommRing B] [HenselianLocalRing B]
    [Algebra S T] [Algebra S B], IsLocalHom (algebraMap S B) → Algebra.LocalIndEtale S T →
    ∀ j : ResidueField T →+* ResidueField B,
      (∀ s : S, j (residue T (algebraMap S T s)) = residue B (algebraMap S B s)) →
      ∃! ψ : T →ₐ[S] B, IsLocalHom (ψ : T →+* B) ∧ ∀ t : T, residue B (ψ t) = j (residue T t)

def IndEtaleMapInjective : Prop :=
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (S T : Subalgebra k EH) (hST : S ≤ T),
    IsLocalIndEtaleOver S T → ∀ (B : Type u) [CommRing B] [IsDomain B] (ψ : T →+* B),
      Function.Injective (ψ.comp (Subalgebra.inclusion hST).toRingHom) → Function.Injective ψ

variable {k Ω}

theorem sliceChartEmbeddingClause_of_liftingClause (hNorm : ChartRingIntegrallyClosed k Ω) (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) (hpsi : SliceChartLiftingClause k Ω) :
    SliceChartEmbeddingClause k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hS cmp hcmp Vh hVh uth huth epsh heps qA ρH ups n' hH MonH PosH e _ hval _
    CH₂ hrat _ h1 hres
  obtain ⟨hfr, g, hi, hii, hiii⟩ := sliceChartGaloisEmbedding_of_sliceFlow_of_sliceFoliation hNorm h5 h6 n ρ E D P hP hGG EH jH hS cmp hcmp Vh hVh uth huth epsh
    heps qA ρH ups n' hH MonH PosH hval CH₂ hrat h1
  obtain ⟨hex, hall⟩ := hpsi n ρ E D P hP hGG EH jH hS cmp hcmp Vh hVh uth huth epsh heps qA ρH ups n' hH MonH PosH
    hval CH₂ hrat hres g hi hiii
  exact ⟨hfr, g, hi, hii, hiii, hex, hall⟩

end PsiPart

section EnlPart

def SliceChartResidueEnlargement : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D), P.IsAdmissible n ρ → IsFreeStronglyGoodAtCentreLocalization P.chart →
  ∀ (EH : Type u) [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH), P.IsSliceMap jH →
  ∀ cmp : P.chart.R →+* ChartCompletion P.chart, IsCompletionMap P.chart cmp → ∀ Vh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart),
    IsCompletionDerivationExtension P.chart cmp P.normalizedDerivation Vh → ∀ uth : ChartCompletion P.chart, IsCompletionImage P.chart cmp P.sliceElement uth →
  ∀ epsh : ChartCompletion P.chart →+* Ω, P.IsContinuousPointExtension cmp epsh →
  ∀ (qA : Ideal (P.sliceAffineRing jH)) (ρH : P.sliceAffineRing jH →ₐ[k] Ω) (ups n' : Fin D.numBoundary → EH), P.IsSliceDataObjects jH cmp Vh uth epsh qA ρH ups n' →
  ∀ (MonH : Finset (P.sliceAffineRing jH)) (PosH : Finset ℝ) (e : ℝ), P.SliceListsAdmissible jH uth epsh qA ρH ups MonH PosH e →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).IsValidWithoutDensity (n - 1) (ρ - 1) →
    (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅).StandingConventions →
  ∀ CH : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅), CH.IsOfRationalType → CH.IsFreeStronglyGood →
    MonomialClauseAt k Ω P jH ups CH →
    ∃ CH₂ : RationalChart (P.sliceData jH qA (fun i => n' i ^ P.gradingExponent) n' ρH MonH PosH ∅),
      IsFiniteResidueEnlargement CH CH₂ ∧ CH₂.IsOfRationalType ∧ CH₂.IsFreeStronglyGood ∧ MonomialClauseAt k Ω P jH ups CH₂ ∧ ResidueInclusionClauseAt k Ω P jH cmp Vh uth epsh CH₂

end EnlPart

def IndEtaleLiftingUnique : Prop :=
  ∀ (S T B : Type u) [CommRing S] [IsLocalRing S] [CommRing T] [IsLocalRing T] [CommRing B] [IsLocalRing B]
    [Algebra S T] [Algebra S B], Algebra.LocalIndEtale S T →
    ∀ ψ₁ ψ₂ : T →ₐ[S] B, IsLocalHom (ψ₁ : T →+* B) → IsLocalHom (ψ₂ : T →+* B) →
      (∀ t : T, residue B (ψ₁ t) = residue B (ψ₂ t)) → ψ₁ = ψ₂

section OKK

variable {Ω}

def closedUnitBall (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Subring Ω where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  zero_mem' := by simp
  add_mem' {a b} ha hb := le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ha hb)
  neg_mem' {a} ha := by simpa using ha

theorem isUnit_closedUnitBall_iff (x : closedUnitBall Ω) : IsUnit x ↔ ‖(x : Ω)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg (fun y : closedUnitBall Ω => (y : Ω)) u.mul_inv
    simp only [Subring.coe_mul, Subring.coe_one] at h
    exact norm_eq_one_of_mul_eq_one (u : closedUnitBall Ω).2 ((u⁻¹ : (closedUnitBall Ω)ˣ) : closedUnitBall Ω).2 h
  · intro h
    have hx0 : (x : Ω) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    refine IsUnit.of_mul_eq_one (b := ⟨(x : Ω)⁻¹, show ‖(x : Ω)⁻¹‖ ≤ 1 by rw [norm_inv, h, inv_one]⟩) (Subtype.ext ?_)
    show (x : Ω) * (x : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ hx0

instance instIsLocalRingClosedUnitBall : IsLocalRing (closedUnitBall Ω) := by
  have : Nontrivial (closedUnitBall Ω) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have ha' : ‖(a : Ω)‖ < 1 := lt_of_le_of_ne a.2 fun h => ha ((isUnit_closedUnitBall_iff a).mpr h)
  have hb' : ‖(b : Ω)‖ < 1 := lt_of_le_of_ne b.2 fun h => hb ((isUnit_closedUnitBall_iff b).mpr h)
  intro hu
  have := (isUnit_closedUnitBall_iff (a + b)).mp hu
  have h2 : ‖(a : Ω) + b‖ < 1 := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha' hb')
  simp only [Subring.coe_add] at this
  rw [this] at h2
  exact lt_irrefl _ h2

theorem residue_closedUnitBall_eq_iff (x y : closedUnitBall Ω) : residue (closedUnitBall Ω) x = residue (closedUnitBall Ω) y ↔ ‖(x : Ω) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_closedUnitBall_iff]
  constructor
  · intro h
    exact lt_of_le_of_ne (x - y).2 h
  · intro h h'
    have e : ((x - y : closedUnitBall Ω) : Ω) = (x : Ω) - y := rfl
    rw [e] at h'
    rw [h'] at h
    exact lt_irrefl _ h

end OKK

theorem norm_sub_lt_one_trans {Ω' : Type*} [NormedField Ω'] [IsUltrametricDist Ω'] {a b c : Ω'} (h1 : ‖a - b‖ < 1)
    (h2 : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

theorem norm_sub_lt_one_symm {Ω' : Type*} [NormedField Ω'] {a b : Ω'} (h : ‖a - b‖ < 1) : ‖b - a‖ < 1 := by
  rwa [norm_sub_rev]

theorem norm_add_sub_add_lt_one {Ω' : Type*} [NormedField Ω'] [IsUltrametricDist Ω'] {a b c d : Ω'} (h1 : ‖a - b‖ < 1)
    (h2 : ‖c - d‖ < 1) : ‖(a + c) - (b + d)‖ < 1 := by
  have e : (a + c) - (b + d) = (a - b) + (c - d) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 h2)

theorem norm_mul_sub_mul_lt_one {Ω' : Type*} [NormedField Ω'] [IsUltrametricDist Ω'] {a b c d : Ω'} (ha : ‖a‖ ≤ 1)
    (hd : ‖d‖ ≤ 1) (h1 : ‖a - b‖ < 1) (h2 : ‖c - d‖ < 1) : ‖a * c - b * d‖ < 1 := by
  have e : a * c - b * d = a * (c - d) + (a - b) * d := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul]
    calc ‖a‖ * ‖c - d‖ ≤ 1 * ‖c - d‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h2
  · rw [norm_mul]
    calc ‖a - b‖ * ‖d‖ ≤ ‖a - b‖ * 1 := mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1

section PsiProof

variable {k Ω}

set_option maxHeartbeats 4000000 in

theorem sliceChartLiftingClause_of_indEtaleLifting (hLift : IndEtaleLifting.{u}) (hInj : IndEtaleMapInjective k) (hUq : IndEtaleLiftingUnique.{u})
    (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) : SliceChartLiftingClause k Ω := by
  intro n ρ E _ _ D P hP hGG EH _ _ jH hS cmp hcmp Vh hVh uth huth epsh heps qA ρH ups n' hH MonH PosH hval CH₂ hrat
    hres g hi hiii
  classical
  obtain ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩ := hP
  have h5' := h5 n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hSH hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSl
  dsimp only at h5'
  obtain ⟨-, -, -, h54⟩ := h5'
  obtain ⟨⟨hadd, hmul, hone, hmpow, -, -, hfix, -, hker, -⟩, -⟩ := (h54 cmp hcmp).2 Vh hVh uth huth
  have hk : ∀ c : k, epsh (completionFlow Vh uth (cmp (algebraMap k P.chart.R c))) = algebraMap k Ω c := by
    intro c
    have e0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) = 0 := P.normalizedDerivation.map_algebraMap c
    have h0 : P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E) ∈ P.chart.R := e0 ▸ P.chart.R.zero_mem
    have hV0 : Vh (cmp (algebraMap k P.chart.R c)) = 0 := by
      rw [hVh _ h0]
      have : (⟨P.normalizedDerivation ((algebraMap k P.chart.R c : P.chart.R) : E), h0⟩ : P.chart.R) = 0 := Subtype.ext e0
      rw [this, map_zero]
    rw [hfix _ hV0, heps.1]
    exact P.chart.toAmbient.commutes c
  let f := twistedEvalAlgHom P cmp Vh uth epsh hadd hmul hone hk
  have hf : ∀ z, jH z = 0 → f z = 0 := by
    intro z hz
    rw [twistedEvalAlgHom_apply, (hker z).mpr ((hS.2.1 z).mp hz), map_zero]
  let ρR := sliceEval P jH f hf
  have hρR : ∀ (z : P.chart.R) (w : EH) (hw : w ∈ jH.range), jH z = w → ρR ⟨w, hw⟩ = f z := by
    intro z w hw hz
    subst hz
    exact sliceEval_apply P jH f hf z hw
  have hP' : P.IsAdmissible n ρ := ⟨hSH, hP1, hR1, hR1R, hComp, hSl⟩
  obtain ⟨⟨-, hOdec, hOK, hOloc, hOint, -, -, -, -, hOz, hAfg, hAn, ⟨M, hMp, hMiff, hOH⟩, hIE, hHO⟩, -⟩ :=
    (h6 n ρ E D P hP' hGG).2 EH jH hS

  have hepsH : ∀ (w : EH) (hw : w ∈ jH.range), P.slicePoint jH cmp Vh uth epsh w = ρR ⟨w, hw⟩ := by
    intro w hw
    have hex : ∃ z : P.chart.R, jH z = w := hw
    simp only [SliceChoices.slicePoint, dif_pos hex]
    rw [hρR _ w hw hex.choose_spec]
    rfl
  have hρle : ∀ x : jH.range, ‖ρR x‖ ≤ 1 := by
    intro x
    obtain ⟨z, hz⟩ := x.2
    have e : ρR x = f z := hρR z x x.2 hz
    rw [e, twistedEvalAlgHom_apply]
    exact norm_epsh_le_one P hSH.isOfRationalType.1 cmp hcmp epsh heps _

  obtain ⟨-, hHL, hvm, hspan, -⟩ := hSH.isOfRationalType.1.isHenselizationAtOrigin
  letI := hHL
  have hsmall : ∀ f ∈ chartCompletionMaxIdeal P.chart, ‖epsh f‖ < 1 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [← hcmp.2 v, heps.1]
      have hnu : ¬ IsUnit (P.chart.vars v) := fun hu => (IsLocalRing.mem_maximalIdeal (P.chart.vars v)).mp (hvm v) hu
      exact (hSH.isOfRationalType.1.not_isUnit_iff_norm_toAmbient_lt_one _).mp hnu
    | zero => rw [map_zero, norm_zero]; exact one_pos
    | add x y _ _ hx hy =>
      rw [map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, norm_mul]
      calc ‖epsh a‖ * ‖epsh x‖ ≤ 1 * ‖epsh x‖ :=
            mul_le_mul_of_nonneg_right (norm_epsh_le_one P hSH.isOfRationalType.1 cmp hcmp epsh heps a) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hx
  have hcmpm : ∀ z : P.chart.R, z ∈ maximalIdeal P.chart.R → cmp z ∈ chartCompletionMaxIdeal P.chart := by
    intro z hz
    rw [← hspan] at hz
    refine Submodule.span_induction (p := fun x _ => cmp x ∈ chartCompletionMaxIdeal P.chart) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨v, rfl⟩
      rw [hcmp.2 v]
      exact Ideal.subset_span ⟨v, rfl⟩
    · rw [map_zero]; exact (chartCompletionMaxIdeal P.chart).zero_mem
    · intro x y _ _ hx hy
      rw [map_add]; exact (chartCompletionMaxIdeal P.chart).add_mem hx hy
    · intro a x _ hx
      rw [smul_eq_mul, map_mul]; exact (chartCompletionMaxIdeal P.chart).mul_mem_left _ hx

  have hlocR : ∀ t : jH.range, ¬ IsUnit t → ‖ρR t‖ < 1 := by
    intro t ht
    obtain ⟨z, hz⟩ := t.2
    have hzm : z ∈ maximalIdeal P.chart.R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hzu
      apply ht
      have e : t = jH.rangeRestrict z := Subtype.ext hz.symm
      rw [e]
      exact hzu.map _
    have e : ρR t = f z := hρR z t t.2 hz
    rw [e, twistedEvalAlgHom_apply]
    exact hsmall _ (by simpa using hmpow 1 (cmp z) (by simpa using hcmpm z hzm))

  obtain ⟨-, hOdec, hOK, -, -, -, -, -, -, hOz, -, -, -, hIE, hHO⟩ := (h6 n ρ E D P hP' hGG).2 EH jH hS |>.1
  obtain ⟨hκR, hHLR, hvmR, hspanR, hUPR⟩ := hHO
  letI := hHLR
  letI iLR : IsLocalRing (P.sliceRing jH) := hHLR.toIsLocalRing
  obtain ⟨r, ⟨hr1, hr2⟩, -⟩ := hUPR (P.sliceCoefficientField jH) (fun _ => 0) (fun _ => (maximalIdeal (P.sliceCoefficientField jH)).zero_mem)
  have hrfix : ∀ c : P.sliceCoefficientField jH, r ⟨c, hκR c c.2⟩ = c := fun c => by rw [hr1 c (hκR c c.2)]; rfl
  have hrm : ∀ t ∈ maximalIdeal (P.sliceRing jH), r t = 0 := by
    intro t ht
    rw [← hspanR] at ht
    refine Submodule.span_induction (p := fun x _ => r x = 0) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨v, rfl⟩; exact hr2 v
    · exact map_zero r
    · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
    · intro a x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
  let ικ : P.sliceCoefficientField jH → P.sliceRing jH := fun c => ⟨c, hκR c c.2⟩
  let ρT : P.sliceRing jH →ₐ[k] Ω := ρR
  have hρTle : ∀ x : P.sliceRing jH, ‖ρT x‖ ≤ 1 := fun x => hρle x
  have hlocT : ∀ t : P.sliceRing jH, ¬ IsUnit t → ‖ρT t‖ < 1 := fun t ht => hlocR t ht
  have hepsT : ∀ (w : EH) (hw : w ∈ P.sliceRing jH), P.slicePoint jH cmp Vh uth epsh w = ρT ⟨w, hw⟩ := fun w hw => hepsH w hw
  have hresid : ∀ t : P.sliceRing jH, t - ικ (r t) ∈ maximalIdeal (P.sliceRing jH) := by
    intro t
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have h0 : r (t - ικ (r t)) = 0 := by rw [map_sub, hrfix, sub_self]
    have := hu.map r
    rw [h0] at this
    exact not_isUnit_zero this

  obtain ⟨hch, hA, hrB, hrQ, hS4⟩ := hrat
  obtain ⟨-, hHL2, -, -, -⟩ := hch.isHenselizationAtOrigin
  letI := hHL2
  letI iLR2 : IsLocalRing CH₂.R := hHL2.toIsLocalRing
  have res2 : ∀ x y : CH₂.R, residue CH₂.R x = residue CH₂.R y ↔ ‖CH₂.toAmbient x - CH₂.toAmbient y‖ < 1 := by
    intro x y
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, ← map_sub]
    exact hch.not_isUnit_iff_norm_toAmbient_lt_one _
  have hmax2 : ∀ x : CH₂.R, x ∈ maximalIdeal CH₂.R → ‖CH₂.toAmbient x‖ < 1 := fun x hx =>
    (hch.not_isUnit_iff_norm_toAmbient_lt_one x).mp ((mem_maximalIdeal x).mp hx)

  have hres' : ∀ c ∈ P.sliceCoefficientField jH, ∃ c'' ∈ CH₂.κ, ∃ h : c'' ∈ CH₂.R,
      ‖CH₂.toAmbient ⟨c'', h⟩ - P.slicePoint jH cmp Vh uth epsh c‖ < 1 := hres
  choose c2 _hc2κ hc2R hc2 using hres'
  let cc : P.sliceCoefficientField jH → CH₂.R := fun c => ⟨c2 c c.2, hc2R c c.2⟩
  have hcc : ∀ c : P.sliceCoefficientField jH, ‖CH₂.toAmbient (cc c) - ρT (ικ c)‖ < 1 := by
    intro c
    have h := hc2 c c.2
    rw [hepsT _ (hκR c c.2)] at h
    exact h
  have hρι1 : ρT (ικ 1) = 1 := by
    have : ικ 1 = 1 := Subtype.ext rfl
    rw [this, map_one]
  let τ0 : P.sliceCoefficientField jH →+* ResidueField CH₂.R :=
    { toFun := fun c => residue CH₂.R (cc c)
      map_one' := by
        show residue CH₂.R (cc 1) = residue CH₂.R 1
        rw [res2, map_one]
        have := hcc 1
        rwa [hρι1] at this
      map_mul' := fun a b => by
        show residue CH₂.R (cc (a * b)) = residue CH₂.R (cc a) * residue CH₂.R (cc b)
        rw [← map_mul, res2, map_mul]
        have e : ρT (ικ (a * b)) = ρT (ικ a) * ρT (ικ b) := by
          rw [← map_mul]; rfl
        refine norm_sub_lt_one_trans (hcc (a * b)) ?_
        rw [e]
        exact norm_mul_sub_mul_lt_one (hρle _) (hch.norm_toAmbient_le_one _) (norm_sub_lt_one_symm (hcc a)) (norm_sub_lt_one_symm (hcc b))
      map_zero' := by
        show residue CH₂.R (cc 0) = residue CH₂.R 0
        rw [res2, map_zero]
        have := hcc 0
        have e : ρT (ικ 0) = 0 := by
          have : ικ 0 = 0 := Subtype.ext rfl
          rw [this, map_zero]
        rwa [e] at this
      map_add' := fun a b => by
        show residue CH₂.R (cc (a + b)) = residue CH₂.R (cc a) + residue CH₂.R (cc b)
        rw [← map_add, res2, map_add]
        have e : ρT (ικ (a + b)) = ρT (ικ a) + ρT (ικ b) := by
          rw [← map_add]; rfl
        refine norm_sub_lt_one_trans (hcc (a + b)) ?_
        rw [e]
        exact norm_add_sub_add_lt_one (norm_sub_lt_one_symm (hcc a)) (norm_sub_lt_one_symm (hcc b)) }
  let j : ResidueField (P.sliceRing jH) →+* ResidueField CH₂.R :=
    Ideal.Quotient.lift (maximalIdeal (P.sliceRing jH)) (τ0.comp r) (fun a ha => by
      rw [RingHom.comp_apply, hrm a ha, map_zero])
  have hj : ∀ t : P.sliceRing jH, j (residue (P.sliceRing jH) t) = residue CH₂.R (cc (r t)) := fun t => rfl

  obtain ⟨⟨hregS⟩, -⟩ := ((h6 n ρ E D P hP' hGG).2 EH jH hS).1
  letI : IsLocalRing (P.sliceScaledNormalization jH) := hregS.toIsLocalRing
  obtain ⟨hSRle, hLIE⟩ := id hIE
  letI : Algebra (P.sliceScaledNormalization jH) (P.sliceRing jH) := (Subalgebra.inclusion hSRle).toRingHom.toAlgebra
  let gS : P.sliceScaledNormalization jH →+* CH₂.R :=
    { toFun := fun w => ⟨g w, (hi w w.2).1⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g (a : EH) b)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g (a : EH) b) }
  letI : Algebra (P.sliceScaledNormalization jH) CH₂.R := gS.toAlgebra
  have unitIn_of : ∀ (Sx : Subalgebra k EH) (x : Sx), IsUnit x → IsUnitIn Sx x := by
    intro Sx x hx
    obtain ⟨u, rfl⟩ := hx
    have h2 : ((u : Sx) : EH) * ((u⁻¹ : Sxˣ) : Sx) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
    refine ⟨(u : Sx).2, left_ne_zero_of_mul_eq_one h2, ?_⟩
    rw [(eq_inv_of_mul_eq_one_right h2).symm]
    exact Subtype.mem _
  have isUnit_of : ∀ (Sx : Subalgebra k EH) (x : Sx), IsUnitIn Sx x → IsUnit x := by
    rintro Sx x ⟨-, h0, hinv⟩
    refine IsUnit.of_mul_eq_one (b := ⟨(x : EH)⁻¹, hinv⟩) (Subtype.ext ?_)
    show (x : EH) * (x : EH)⁻¹ = 1
    exact mul_inv_cancel₀ h0
  have hlocSB : IsLocalHom (algebraMap (P.sliceScaledNormalization jH) CH₂.R) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have hm : IsInMaximalIdeal (P.sliceScaledNormalization jH) a := ⟨a.2, fun hU => hna (isUnit_of _ a hU)⟩
    exact (hiii a hm).2 (unitIn_of _ _ ha)
  have hcompat : ∀ s : P.sliceScaledNormalization jH, j (residue (P.sliceRing jH) (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) s)) =
      residue CH₂.R (algebraMap (P.sliceScaledNormalization jH) CH₂.R s) := by
    intro s
    set t := algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) s with ht
    rw [hj, res2]
    have e1 : CH₂.toAmbient (algebraMap (P.sliceScaledNormalization jH) CH₂.R s) = ρT t := by
      have hmem := (hi s s.2).1
      have h := (hi s s.2).2
      simp only [RationalChart.epsExtended, dif_pos hmem] at h
      exact h.trans (hepsT s (hSRle s.2))
    rw [e1]
    refine norm_sub_lt_one_trans (hcc (r t)) ?_
    have hnu : ¬ IsUnit (t - ικ (r t)) := (mem_maximalIdeal _).mp (hresid t)
    have := hlocT _ hnu
    rw [map_sub] at this
    exact norm_sub_lt_one_symm this
  obtain ⟨ψS, ⟨hψloc, hψres⟩, hψuniq⟩ := hLift (P.sliceScaledNormalization jH) (P.sliceRing jH) CH₂.R hlocSB hLIE j hcompat
  have hgk : ∀ c : k, g (algebraMap k EH c) = algebraMap k EH c := by
    intro c
    rw [IsScalarTower.algebraMap_apply k (P.sliceField jH) EH c]
    exact g.commutes _
  let ψ : P.sliceRing jH →ₐ[k] CH₂.R :=
    { (ψS : P.sliceRing jH →+* CH₂.R) with
      commutes' := fun c => by
        have e : algebraMap k (P.sliceRing jH) c = algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) (algebraMap k (P.sliceScaledNormalization jH) c) :=
          Subtype.ext rfl
        show ψS (algebraMap k (P.sliceRing jH) c) = algebraMap k CH₂.R c
        rw [e, ψS.commutes]
        exact Subtype.ext (hgk c) }

  have hres_of : ∀ ψ' : P.sliceRing jH →ₐ[k] CH₂.R, P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ' →
      ∀ t : P.sliceRing jH, ‖CH₂.toAmbient (ψ' t) - ρT t‖ < 1 ∧ residue CH₂.R (ψ' t) = j (residue (P.sliceRing jH) t) := by
    rintro ψ' ⟨hl', -, hc'⟩ t
    have hmt : t - ικ (r t) ∈ maximalIdeal (P.sliceRing jH) := hresid t
    have hψm : ψ' t - ψ' (ικ (r t)) ∈ maximalIdeal CH₂.R := by
      rw [← map_sub]
      exact (mem_maximalIdeal _).mpr (fun hu => (mem_maximalIdeal _).mp hmt (hl'.map_nonunit _ hu))
    have h1 : ‖CH₂.toAmbient (ψ' t) - CH₂.toAmbient (ψ' (ικ (r t)))‖ < 1 := by
      rw [← map_sub]; exact hmax2 _ hψm
    have h2 : ‖CH₂.toAmbient (ψ' (ικ (r t))) - ρT (ικ (r t))‖ < 1 := by
      have := hc' (ικ (r t)) (r t).2
      rwa [hepsT _ (ικ (r t)).2] at this
    have h3 : ‖ρT (ικ (r t)) - ρT t‖ < 1 := by
      have hnu : ¬ IsUnit (t - ικ (r t)) := (mem_maximalIdeal _).mp hmt
      have := hlocT _ hnu
      rw [map_sub] at this
      exact norm_sub_lt_one_symm this
    refine ⟨norm_sub_lt_one_trans h1 (norm_sub_lt_one_trans h2 h3), ?_⟩
    rw [hj, res2]
    exact norm_sub_lt_one_trans h1 (norm_sub_lt_one_trans h2 (norm_sub_lt_one_symm (hcc (r t))))
  have hgood : P.IsGoodSliceChartMap jH cmp Vh uth epsh CH₂.R CH₂.toAmbient g ψ := by
    refine ⟨⟨fun a ha => hψloc.map_nonunit a ha⟩, fun w hw => ?_, fun w hw => ?_⟩
    · have e : w = algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) ⟨w, hw⟩ := Subtype.ext rfl
      have := ψS.commutes ⟨w, hw⟩
      show ((ψS w : CH₂.R) : EH) = g w
      rw [e, this]
      rfl
    · have h1 := hψres w
      rw [hj, res2] at h1
      have hr : r w = ⟨w, hw⟩ := hrfix ⟨w, hw⟩
      rw [hr] at h1
      have h2 : ‖CH₂.toAmbient (cc ⟨w, hw⟩) - ρT w‖ < 1 := hcc ⟨w, hw⟩
      rw [hepsT w w.2]
      exact norm_sub_lt_one_trans h1 h2
  refine ⟨⟨ψ, hgood, fun ψ' hψ' => ?_⟩, fun ψ' hψ' => ⟨?_, fun w => ?_⟩⟩
  ·
    let ψ'S : P.sliceRing jH →ₐ[P.sliceScaledNormalization jH] CH₂.R :=
      { (ψ' : P.sliceRing jH →+* CH₂.R) with
        commutes' := fun s => Subtype.ext (hψ'.2.1 (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) s) s.2) }
    have hu := hψuniq ψ'S ⟨⟨fun a ha => hψ'.1.map_nonunit a ha⟩, fun t => (hres_of ψ' hψ' t).2⟩
    exact AlgHom.ext fun t => congrArg (fun F : P.sliceRing jH →ₐ[P.sliceScaledNormalization jH] CH₂.R => F t) hu
  ·
    refine hInj EH (P.sliceScaledNormalization jH) (P.sliceRing jH) hSRle hIE CH₂.R (ψ' : P.sliceRing jH →+* CH₂.R) ?_
    intro a b hab
    have ha := hψ'.2.1 (Subalgebra.inclusion hSRle a) a.2
    have hb := hψ'.2.1 (Subalgebra.inclusion hSRle b) b.2
    have h : ((ψ' (Subalgebra.inclusion hSRle a) : CH₂.R) : EH) = ψ' (Subalgebra.inclusion hSRle b) :=
      congrArg Subtype.val hab
    exact Subtype.ext (g.injective (ha.symm.trans (h.trans hb)))
  ·
    let epsO : CH₂.R →+* closedUnitBall Ω := (CH₂.toAmbient : CH₂.R →+* Ω).codRestrict (closedUnitBall Ω) (fun x => hch.norm_toAmbient_le_one x)
    let ρO : P.sliceRing jH →+* closedUnitBall Ω := (ρT : P.sliceRing jH →+* Ω).codRestrict (closedUnitBall Ω) (fun x => hρTle x)
    letI : Algebra (P.sliceScaledNormalization jH) (closedUnitBall Ω) := (ρO.comp (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH))).toAlgebra
    have hgS : ∀ s : P.sliceScaledNormalization jH, CH₂.toAmbient (ψ' (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) s)) =
        ρT (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) s) := by
      intro s
      have hmem := (hi s s.2).1
      have h := (hi s s.2).2
      simp only [RationalChart.epsExtended, dif_pos hmem] at h
      have e : ψ' (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) s) = ⟨g s, hmem⟩ :=
        Subtype.ext (hψ'.2.1 (algebraMap (P.sliceScaledNormalization jH) (P.sliceRing jH) s) s.2)
      rw [e]
      exact h.trans (hepsT s (hSRle s.2))
    let ψ₁ : P.sliceRing jH →ₐ[P.sliceScaledNormalization jH] closedUnitBall Ω :=
      { (epsO.comp (ψ' : P.sliceRing jH →+* CH₂.R)) with
        commutes' := fun s => Subtype.ext (hgS s) }
    let ψ₂ : P.sliceRing jH →ₐ[P.sliceScaledNormalization jH] closedUnitBall Ω := { ρO with commutes' := fun s => rfl }
    have hl1 : IsLocalHom (ψ₁ : P.sliceRing jH →+* closedUnitBall Ω) := by
      refine ⟨fun a ha => ?_⟩
      have h1 : ‖CH₂.toAmbient (ψ' a)‖ = 1 := (isUnit_closedUnitBall_iff _).mp ha
      have h2 : IsUnit (ψ' a) := by
        by_contra hn
        have := (hch.not_isUnit_iff_norm_toAmbient_lt_one _).mp hn
        rw [h1] at this
        exact lt_irrefl _ this
      exact hψ'.1.map_nonunit a h2
    have hl2 : IsLocalHom (ψ₂ : P.sliceRing jH →+* closedUnitBall Ω) := by
      refine ⟨fun a ha => ?_⟩
      have h1 : ‖ρT a‖ = 1 := (isUnit_closedUnitBall_iff _).mp ha
      by_contra hn
      have := hlocT a hn
      rw [h1] at this
      exact lt_irrefl _ this
    have heq := hUq (P.sliceScaledNormalization jH) (P.sliceRing jH) (closedUnitBall Ω) hLIE ψ₁ ψ₂ hl1 hl2 (fun t => by
      rw [residue_closedUnitBall_eq_iff]
      exact (hres_of ψ' hψ' t).1)
    have h := congrArg (fun F : P.sliceRing jH →ₐ[P.sliceScaledNormalization jH] closedUnitBall Ω => ((F w : closedUnitBall Ω) : Ω)) heq
    rw [hepsT w w.2]
    exact h

theorem sliceChartEmbeddingClause_of_indEtale (hNorm : ChartRingIntegrallyClosed k Ω) (hLift : IndEtaleLifting.{u}) (hInj : IndEtaleMapInjective k)
    (hUq : IndEtaleLiftingUnique.{u}) (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) : SliceChartEmbeddingClause k Ω :=
  sliceChartEmbeddingClause_of_liftingClause hNorm h5 h6 (sliceChartLiftingClause_of_indEtaleLifting hLift hInj hUq h5 h6)

end PsiProof

end

end Foliation.AllRanks.Local.Slicing
