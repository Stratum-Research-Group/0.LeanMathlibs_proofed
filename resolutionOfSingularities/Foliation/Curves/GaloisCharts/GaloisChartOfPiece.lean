import Foliation.Curves.GaloisCharts.AwayLocalizationFunctionField

open AlgebraicGeometry CategoryTheory Polynomial

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

abbrev ChartSplittingField (K : Type u) [Field K] (m : ℕ) (G : K) : Type u := (galoisChartPoly K m G).SplittingField

section Basic
variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]

theorem ringDominates_trans {R₁ R₂ R₃ : Set K} (h₁ : RingDominates R₁ R₂) (h₂ : RingDominates R₂ R₃) :
    RingDominates R₁ R₃ :=
  ⟨h₁.1.trans h₂.1, fun z hz => (h₁.2 z hz).trans (h₂.2 z (h₁.1 hz))⟩

theorem isLocalRingOfPiece_top_of_hasFractionField (A : Subalgebra k K) (hA : HasFractionField k A) : IsLocalRingOfPiece k A ⊤ := by
  refine ⟨⊥, Ideal.isPrime_bot, ?_⟩
  ext z
  simp only [Algebra.coe_top, Set.mem_univ, true_iff]
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA z
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, rfl⟩
  rw [Ideal.mem_bot]
  intro h; exact hb0 (congrArg Subtype.val h)

variable {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem mem_integralClosureIn_iff (A : Subalgebra k K) (x : L) : x ∈ integralClosureIn k A L ↔ _root_.IsIntegral A x := Iff.rfl

theorem hasFractionField_mono {S T : Subalgebra k L} (hST : S ≤ T) (hS : HasFractionField k S) : HasFractionField k T := fun x => by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hS x
  exact ⟨a, hST ha, b, hST hb, hb0, rfl⟩

theorem awaySubalgebra_map_eq_of_stable (E : Subalgebra k L) (f : L) (σ : L ≃ₐ[k] L) (hE : E.map σ.toAlgHom = E)
    (hf : σ f = f) : (awaySubalgebra k E f).map σ.toAlgHom = awaySubalgebra k E f := by
  rw [awaySubalgebra, AlgHom.map_adjoin, Set.image_insert_eq]
  have h1 : (σ.toAlgHom : L → L) f⁻¹ = f⁻¹ := by
    change σ f⁻¹ = f⁻¹
    rw [map_inv₀, hf]
  have h2 : (σ.toAlgHom : L → L) '' (E : Set L) = (E : Set L) := by
    have := congrArg (fun S : Subalgebra k L => (S : Set L)) hE
    simpa using this
  rw [h1, h2]

end Basic

theorem isLogCanonicalAt_scaledDerivation_at_maximal (R : Hironaka.ResolutionRule.{u}) (hR : IsFunctorialEquivariantResolutionRule R)
    (h12 : NotGoodDerivationHasIncreasingDivisorialValuation.{u}) (h4b : ChartDerivationNotIncreasingOverNonLcLocus.{u}) (h4c : ChartDerivationGoodOverLcLocus.{u}) (h6d : DescendedResolutionDominatesModel.{u})
    (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (D : Derivation k K K) (hD : D ≠ 0)
    {sX sW : ℕ} (AX : Fin sX → Subalgebra k K) (AW : Fin sW → Subalgebra k K) (m : ℕ)
    (hW : IsPartialResolutionSetup k D AW AX m) (hXsm : ∀ j, Algebra.Smooth k (AX j)) (hm : 0 < m)
    (A : Subalgebra k K) (G l : K) (hP : IsDeltaEquationPiece k D AW AX m A G l)
    (g ζ : L) (hGC : IsGaloisChart k A m G g ζ (integralClosureIn k A L)) (hFG : (integralClosureIn k A L).FG)
    (δ : Derivation k L L) (hδ : IsChartDerivation k D l g δ) (hδ0 : δ ≠ 0)
    (hδO : ∀ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hFG, ∀ a ∈ O, δ a ∈ O)
    (hreg : ∀ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hFG, IsRegularLocalRing O)
    (E : Subalgebra k L) (hEfg : E.FG) (hEfrac : HasFractionField k E)
    (hEmem : ∀ O, IsLocalRingOfPiece k E O → O ∈ resolutionLocalRings R k (integralClosureIn k A L) hFG)
    (hAE : ∀ a ∈ A, algebraMap K L a ∈ E) :
    ∀ O : Subalgebra k L, (∃ P : Ideal E, P.IsMaximal ∧ (O : Set L) = localizationSet k E P) → IsLogCanonicalAt k O ⇑δ := by
  rintro O ⟨P, hPm, hO⟩
  have hmem := hEmem O ⟨P, hPm.isPrime, hO⟩
  by_contra hng
  obtain ⟨μ, hμdiv, hμO, hμ⟩ := h12 k L E hEfg hEfrac P hPm O hO (hreg O hmem) δ hδ0 (hδO O hmem) hng
  have hEO : ∀ e ∈ E, e ∈ O := by
    intro e he
    have : e ∈ (O : Set L) := by
      rw [hO]
      refine ⟨⟨e, he⟩, 1, fun h1 => hPm.ne_top ((Ideal.eq_top_iff_one P).2 h1), by simp⟩
    exact this
  by_cases hZ : ∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX →
      ValuationDominates (μ.comap (algebraMap K L)) (OX : Set K) → ¬ InLogCanonicalLocus k D OX
  · obtain ⟨f, hf0, hf⟩ := h4b k K L D hD sX AX sW AW m hW hm A G l hP g hGC.2.2.2.1 δ hδ μ hμdiv
      (fun a ha => (hμO _ (hEO _ (hAE a ha))).1) hZ
    have h1 := hμ f hf0
    simp only [one_smul, add_zero] at hf
    exact absurd hf (not_le.2 h1)
  · push Not at hZ
    obtain ⟨OX, hOX, hdomX, hlc⟩ := hZ
    obtain ⟨Rr, hRr, hdom1⟩ := h6d R hR k K L AW A hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hFG O hmem
    obtain ⟨R', hR', hdom2⟩ := hW.2.2.2.2.1 Rr hRr
    have hd3 : RingDominates (R' : Set K) (comapBaseField k K O : Set K) := ringDominates_trans hdom2 hdom1
    have hvd := valuationDominates_comapBaseField (K := K) k μ O hμO
    have hVO := ringDominates_nonnegValuationSubring _ hvd
    have hkV : IsValuationRingOver k (nonnegValuationSubring (μ.comap (algebraMap K L))) := by
      apply isValuationRingOver_nonnegValuationSubring
      intro c hc
      change μ (algebraMap K L (algebraMap k K c)) = 0
      rw [← IsScalarTower.algebraMap_apply]
      exact hμdiv.1 c hc
    have hsep := hW.1.2.1 _ hkV R' OX hR' hOX (ringDominates_trans hd3 hVO) (ringDominates_nonnegValuationSubring _ hdomX)
    subst hsep
    exact hng (h4c R hR k K L D hD sX AX sW AW m hW hXsm A G l hP g ζ hGC hFG δ hδ O hmem R' hR' hd3 hlc)

theorem exists_galoisChart_smoothAwayCover_logCanonical (R : Hironaka.ResolutionRule.{u}) (hR : IsFunctorialEquivariantResolutionRule R)
    (h2a : IntegralClosureGaloisProperties.{u}) (h2b : ChartDerivationPreservesIntegralClosure.{u}) (h3a : ResolutionLocalRingsProperties.{u}) (h12 : NotGoodDerivationHasIncreasingDivisorialValuation.{u})
    (h4b : ChartDerivationNotIncreasingOverNonLcLocus.{u}) (h4c : ChartDerivationGoodOverLcLocus.{u}) (h5b : ExistsLogCanonicalSaturationCover.{u})
    (h6d : DescendedResolutionDominatesModel.{u})
    (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (hD : D ≠ 0)
    {sX sW : ℕ} (AX : Fin sX → Subalgebra k K) (AW : Fin sW → Subalgebra k K) (m : ℕ)
    (hW : IsPartialResolutionSetup k D AW AX m) (hXsm : ∀ j, Algebra.Smooth k (AX j)) (hm : 0 < m)
    (A : Subalgebra k K) (G l : K) (hP : IsDeltaEquationPiece k D AW AX m A G l) :
    ∃ (g ζ : ChartSplittingField K m G) (DL : Derivation k (ChartSplittingField K m G) (ChartSplittingField K m G)) (n : ℕ)
      (E : Fin n → Subalgebra k (ChartSplittingField K m G)) (n' : Fin n → ℕ) (h : ∀ q, Fin (n' q) → E q),
      IsGaloisChart k A m G g ζ (integralClosureIn k A (ChartSplittingField K m G)) ∧ g ≠ 0 ∧ algebraMap K (ChartSplittingField K m G) l ≠ 0 ∧
      (∀ c : K, DL (algebraMap K (ChartSplittingField K m G) c) = algebraMap K (ChartSplittingField K m G) (D c)) ∧
      (∀ (hFG : (integralClosureIn k A (ChartSplittingField K m G)).FG) (O : Subalgebra k (ChartSplittingField K m G)),
        O ∈ resolutionLocalRings R k (integralClosureIn k A (ChartSplittingField K m G)) hFG ↔
          ∃ q r, IsLocalRingOfPiece k (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)) O) ∧
      ∀ q r, (h q r : ChartSplittingField K m G) ≠ 0 ∧
        (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)).FG ∧ HasFractionField k (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)) ∧
        Algebra.Smooth k (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)) ∧ ζ ∈ awaySubalgebra k (E q) (h q r : ChartSplittingField K m G) ∧
        (∀ σ : ChartSplittingField K m G ≃ₐ[K] ChartSplittingField K m G, (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)).map
            (σ.restrictScalars k).toAlgHom = awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)) ∧
        ∃ θ : Derivation k (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)) (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)),
          GeneratesSaturation ((g⁻¹ * algebraMap K (ChartSplittingField K m G) l) • DL) θ ∧
          ∀ p : Ideal (awaySubalgebra k (E q) (h q r : ChartSplittingField K m G)), p.IsMaximal → LogCanonicalAt θ p := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hP' := hP
  obtain ⟨hAfg, hAfrac, hAic, hAloc, hAdelta, hl0, hAgen⟩ := hP'
  have hG0 : G ≠ 0 := (hAdelta ⊤ (isLocalRingOfPiece_top_of_hasFractionField k A hAfrac)).1
  obtain ⟨g, ζ, hg, hζ, hadj⟩ := exists_galoisChart K m hm G hG0
  have hGC : IsGaloisChart k A m G g ζ (integralClosureIn k A (ChartSplittingField K m G)) :=
    ⟨inferInstance, inferInstance, hm, hg, hζ, hadj, rfl⟩
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm.ne'] at hg
    exact hG0 ((algebraMap K _).injective (by rw [← hg, _root_.map_zero]))
  have hl0' : algebraMap K (ChartSplittingField K m G) l ≠ 0 := (_root_.map_ne_zero_iff _ (algebraMap K _).injective).2 hl0
  obtain ⟨DL, hDL⟩ := exists_derivation_extend_of_isAlgebraic k K (ChartSplittingField K m G) D
  set δ : Derivation k (ChartSplittingField K m G) (ChartSplittingField K m G) := (g⁻¹ * algebraMap K (ChartSplittingField K m G) l) • DL with hδdef
  have hδ : IsChartDerivation k D l g δ := by
    intro a
    rw [hδdef, Derivation.smul_apply, smul_eq_mul, hDL, _root_.map_mul]
    ring
  have hδ0 : δ ≠ 0 := by
    intro h0
    apply hD
    ext a
    have h1 := hδ a
    rw [h0, Derivation.zero_apply] at h1
    have h2 : algebraMap K (ChartSplittingField K m G) (l * D a) = 0 := by
      rcases mul_eq_zero.1 h1.symm with h3 | h3
      · exact absurd h3 (inv_ne_zero hg0)
      · exact h3
    rw [_root_.map_mul] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hl0'
    · rw [Derivation.zero_apply]
      exact (algebraMap K _).injective (by rw [h3, _root_.map_zero])
  obtain ⟨hDfg, hDfrac, hDic, hDgal, hDres⟩ := h2a k K (ChartSplittingField K m G) A hAfg hAfrac hAic
  have hδD := h2b k K (ChartSplittingField K m G) D hD sX AX sW AW m hW hm A G l hP g ζ hGC δ hδ
  obtain ⟨-, -, -, h3iii, -, h3v, -, h3vii⟩ := h3a R hR k (ChartSplittingField K m G) (integralClosureIn k A (ChartSplittingField K m G)) hDfg hDfrac hDic
  obtain ⟨n, E, hE, hEiff⟩ := h3vii (relativeGaloisGroup k K (ChartSplittingField K m G)) (finite_relativeGaloisGroup k K (ChartSplittingField K m G))
    (forall_relativeGaloisGroup_map_eq k K (ChartSplittingField K m G) hDgal)
  have hEfrac : ∀ q, HasFractionField k (E q) := fun q => hasFractionField_mono k (hE q).1 hDfrac
  have hAD : ∀ a ∈ A, algebraMap K (ChartSplittingField K m G) a ∈ integralClosureIn k A (ChartSplittingField K m G) := by
    intro a ha
    have : a ∈ comapBaseField k K (integralClosureIn k A (ChartSplittingField K m G)) := by rw [hDres]; exact ha
    exact this
  have hζD : ζ ∈ integralClosureIn k A (ChartSplittingField K m G) := by
    rw [mem_integralClosureIn_iff]
    refine ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', ?_⟩
    simp [hζ.pow_eq_one]
  have hq : ∀ q, ∃ (n'' : ℕ) (hh : Fin n'' → E q), Ideal.span (Set.range hh) = ⊤ ∧ (∀ r, hh r ≠ 0) ∧
      (∀ r, ∀ σ ∈ relativeGaloisGroup k K (ChartSplittingField K m G), σ (hh r : ChartSplittingField K m G) = hh r) ∧
      ∀ r, ∃ θ : Derivation k (awaySubalgebra k (E q) (hh r : ChartSplittingField K m G)) (awaySubalgebra k (E q) (hh r : ChartSplittingField K m G)),
        GeneratesSaturation δ θ ∧
          ∀ p : Ideal (awaySubalgebra k (E q) (hh r : ChartSplittingField K m G)), p.IsMaximal → LogCanonicalAt θ p := by
    intro q
    exact h5b k (ChartSplittingField K m G) (E q) (hE q).2.1 (hEfrac q) (hE q).2.2.1 (relativeGaloisGroup k K (ChartSplittingField K m G))
      (finite_relativeGaloisGroup k K (ChartSplittingField K m G)) (hE q).2.2.2.1 δ hδ0 ((hE q).2.2.2.2 δ hδD)
      (isLogCanonicalAt_scaledDerivation_at_maximal R hR h12 h4b h4c h6d k K (ChartSplittingField K m G) D hD AX AW m hW hXsm hm A G l hP g ζ hGC hDfg δ hδ hδ0
        (h3v δ hδD) h3iii (E q) (hE q).2.1 (hEfrac q) (fun O hO => (hEiff O).2 ⟨q, hO⟩)
        (fun a ha => (hE q).1 (hAD a ha)))
  choose n' h hspan hne hinv hθ using hq
  have hne' : ∀ q r, (h q r : ChartSplittingField K m G) ≠ 0 := fun q r h0 => hne q r (Subtype.ext h0)
  refine ⟨g, ζ, DL, n, E, n', h, hGC, hg0, hl0', hDL, ?_, ?_⟩
  · intro hFG O
    rw [hEiff O]
    constructor
    · rintro ⟨q, P, hPp, hO⟩
      have : ∃ r, h q r ∉ P := by
        by_contra hc
        push Not at hc
        apply hPp.ne_top
        rw [eq_top_iff, ← hspan q, Ideal.span_le]
        rintro _ ⟨r, rfl⟩
        exact hc r
      obtain ⟨r, hr⟩ := this
      exact ⟨q, r, isLocalRingOfPiece_awaySubalgebra k (E q) (h q r) (hne' q r) P hPp hr O hO⟩
    · rintro ⟨q, r, hO⟩
      exact ⟨q, isLocalRingOfPiece_of_awaySubalgebra k (E q) (h q r) (hne' q r) O hO⟩
  · intro q r
    have hsm := smooth_awaySubalgebra k (E q) (hE q).2.2.1 (h q r) (hne' q r)
    refine ⟨hne' q r, subalgebra_fg_of_smooth k _ hsm, hasFractionField_awaySubalgebra k (E q) (hEfrac q) _, hsm,
      le_awaySubalgebra k (E q) _ ((hE q).1 hζD), ?_, hθ q r⟩
    apply forall_algEquiv_map_eq k K (ChartSplittingField K m G)
    intro σ hσ
    exact awaySubalgebra_map_eq_of_stable k (E q) _ σ ((hE q).2.2.2.1 σ hσ) (hinv q r σ hσ)

end Foliation.Curves.GaloisCharts
