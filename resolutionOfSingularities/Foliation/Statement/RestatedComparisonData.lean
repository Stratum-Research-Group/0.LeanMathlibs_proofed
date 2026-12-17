import Mathlib
import Foliation.Statement.RestatedComparisonRings

universe u

namespace Foliation.Statement.Restated

open IsLocalRing

section Weak
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isWeakKummerData_of_weakData (K : IntermediateField k E) (O : Subalgebra k E) (hO : fractionFieldIn O = K)
    {r' : ℕ} (G n : Fin r' → E) (m : ℕ) (hm : 0 < m) (hG : ∀ i, G i ∈ O) (hn : ∀ i, n i ^ m = G i)
    (M : Ideal (RationalCharts.kummerNormalization K O n m)) (hM : M.IsMaximal)
    (hreg : IsRegularLocalRing (RationalCharts.localizationAt (RationalCharts.kummerNormalization K O n m) M))
    (nb : Fin r' → RationalCharts.localizationAt (RationalCharts.kummerNormalization K O n m) M) (hnb : ∀ i, (nb i : E) = n i)
    (hbd : CodimOne.Local.Statement.IsPartOfRegularSystem nb) :
    IsWeakKummerData O G n m (RationalCharts.localizationAt (RationalCharts.kummerNormalization K O n m) M) := by
  refine ⟨hm, hG, hn, ?_, hreg, ?_⟩
  · unfold IsLocalizedNormalization
    rw [← onor_eq_normalizationIn K O hO n m]
    exact ⟨M, hM, localizationAt_eq_localizationIn _ _ hM.ne_top⟩
  · obtain ⟨nb', h1, h2⟩ := (isPartOfRegularSystem_iff nb).1 hbd
    exact ⟨nb', fun i => by rw [h1, hnb], h2⟩

theorem weakData_of_isWeakKummerData (K : IntermediateField k E) (O : Subalgebra k E) (hO : fractionFieldIn O = K)
    {r' : ℕ} (G n : Fin r' → E) (m : ℕ) (Ot : Subalgebra k E)
    (h : IsWeakKummerData O G n m Ot) :
    ∃ M : Ideal (RationalCharts.kummerNormalization K O n m), M.IsMaximal ∧ Ot = RationalCharts.localizationAt (RationalCharts.kummerNormalization K O n m) M ∧
      ∃ _ : IsRegularLocalRing (RationalCharts.localizationAt (RationalCharts.kummerNormalization K O n m) M),
        ∃ nb : Fin r' → RationalCharts.localizationAt (RationalCharts.kummerNormalization K O n m) M, (∀ i, (nb i : E) = n i) ∧
          CodimOne.Local.Statement.IsPartOfRegularSystem nb := by
  obtain ⟨_, _, _, htilde, hreg, hrsp⟩ := h
  unfold IsLocalizedNormalization at htilde
  rw [← onor_eq_normalizationIn K O hO n m] at htilde
  obtain ⟨M, hM, rfl⟩ := htilde
  have heq := localizationAt_eq_localizationIn (RationalCharts.kummerNormalization K O n m) M hM.ne_top
  refine ⟨M, hM, heq.symm, ?_⟩
  revert hreg hrsp
  rw [← heq]
  intro hreg hrsp
  obtain ⟨nb', h1, h2⟩ := hrsp
  exact ⟨hreg, fun i => (nb' i : _), h1, (isPartOfRegularSystem_iff _).2 ⟨nb', fun _ => rfl, h2⟩⟩

end Weak

section Fields
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fractionField_fg (K : IntermediateField k E) (A : Subalgebra k E) (hA : A.FG) (hfrac : fractionFieldIn A = K) :
    K.FG := by
  obtain ⟨S, hS⟩ := hA
  refine ⟨S, ?_⟩
  rw [← hfrac, fractionFieldIn]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx; exact IntermediateField.subset_adjoin _ _ (hS ▸ Algebra.subset_adjoin hx)
  · rw [IntermediateField.adjoin_le_iff, ← hS]
    exact IntermediateField.algebra_adjoin_le_adjoin k _

theorem le_fractionFieldIn (K : IntermediateField k E) (A O : Subalgebra k E) (hAO : A ≤ O)
    (hfrac : fractionFieldIn A = K) : ∀ z ∈ K, z ∈ fractionFieldIn O := by
  intro z hz
  rw [← hfrac] at hz
  exact IntermediateField.adjoin.mono _ _ _ (fun x hx => hAO hx) hz

end Fields

section DataMain
variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem le_localizationAt (S : Subalgebra k E) (M : Ideal S) (hM : M ≠ ⊤) : S ≤ RationalCharts.localizationAt S M := by
  rw [localizationAt_eq_localizationIn S M hM]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem base_le_localRing (D : RationalCharts.UniformizationData k Ω E) (hp : D.supportPrime.IsPrime) : D.A ≤ D.localRing := le_localizationAt D.A D.supportPrime hp.ne_top

theorem localRing_subset_field (D : RationalCharts.UniformizationData k Ω E) (hAK : (D.A : Set E) ⊆ D.K) : (D.localRing : Set E) ⊆ D.K := by
  intro z hz
  have : D.localRing ≤ D.K.toSubalgebra := by
    rw [RationalCharts.UniformizationData.localRing, Algebra.adjoin_le_iff]
    rintro _ ⟨a, b, _, rfl⟩
    exact IntermediateField.div_mem _ (hAK a.2) (hAK b.2)
  exact this hz

theorem le_onor (K : IntermediateField k E) (O : Subalgebra k E) (hOK : (O : Set E) ⊆ K) {r' : ℕ}
    (n : Fin r' → E) (m : ℕ) : O ≤ RationalCharts.kummerNormalization K O n m := by
  intro z hz
  refine ⟨?_, ?_⟩
  · show IsIntegral O z
    exact isIntegral_algebraMap (x := (⟨z, hz⟩ : O))
  · show z ∈ (IntermediateField.adjoin K _).restrictScalars k
    rw [IntermediateField.mem_restrictScalars]
    exact (IntermediateField.adjoin K _).algebraMap_mem ⟨z, hOK hz⟩

theorem isReductionDatum_of_uniformizationData (hB : ComparisonFacts.{u}) (D : RationalCharts.UniformizationData k Ω E) (n ρ : ℕ) (hv : D.IsValid n ρ)
    (hc : D.StandingConventions) :
    ∃ d, IsReductionDatum n ρ (Module.finrank ℚ (rationalValueGroup D.ρ)) d D.K D.F D.A D.supportPrime D.rootOrder D.G
      D.n D.ρ D.monomials D.positiveValues D.divisorEquations := by
  obtain ⟨hB1, hB2, hB3, hB4, hB5a, hB5b, hB5c, hB6, hB7, hB9⟩ := hB
  obtain ⟨hcore, hset⟩ := hv
  have hb := hcore.toIsValidWithoutGoodOrDensity
  obtain ⟨d, hd⟩ := hB5a k Ω E D.A D.ρ hb.A_fg hb.norm_le_one hb.norm_algebraMap_eq_one
  have hfracA : fractionFieldIn D.A = D.K := fractionFieldIn_eq D.K D.A hb.A_subset_K hb.K_eq_fractions
  have hOK : (D.localRing : Set E) ⊆ D.K := localRing_subset_field D hb.A_subset_K
  have hfracO : fractionFieldIn D.localRing = D.K :=
    fractionFieldIn_eq D.K D.localRing hOK (fun x hx => by
      obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hb.K_eq_fractions x hx
      exact ⟨a, base_le_localRing D hb.supportPrime_isPrime ha, b, base_le_localRing D hb.supportPrime_isPrime hb', hb0, rfl⟩)
  have hOeq : D.localRing = localizationIn D.A D.supportPrime := dataLocalRing_eq D hb.supportPrime_isPrime
  have hFfg : D.F.FG := (hB7 k D.K D.F n hb.trdeg_eq).1

  obtain ⟨M, hM⟩ := Ideal.exists_maximal (RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder)
  obtain ⟨hreg, nb, hnb, hbd⟩ := hb.isWeakKummerData.2.2.2 M hM
  obtain ⟨nbg, hnbg, hgg⟩ := hcore.isFreeStronglyGoodAfterKummer M hM
  have hweakAt := isWeakKummerData_of_weakData D.K D.localRing hfracO D.G D.n D.rootOrder hb.isWeakKummerData.1 hb.isWeakKummerData.2.1 hb.isWeakKummerData.2.2.1 M hM hreg nb hnb hbd
  have hnorm := (hB2 k Ω E D hb.isAlgClosed hb.isAlgebraic hb.A_subset_K hb.A_fg hb.K_eq_fractions hb.A_isIntegrallyClosed hb.supportPrime_isPrime hb.isWeakKummerData M hM).1
    hb.isNormalized
  have hKle : ∀ z ∈ D.K, z ∈ fractionFieldIn (RationalCharts.localizationAt (RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M) :=
    le_fractionFieldIn D.K D.A _ ((base_le_localRing D hb.supportPrime_isPrime).trans ((le_onor D.K D.localRing hOK D.n D.rootOrder).trans
      (le_localizationAt _ M hM.ne_top))) hfracA
  have hGG := restated_isFreeStronglyGood_of_isFreeStronglyGood hB3 D.K D.F _ nbg hb.isAlgebraic hFfg hKle hgg
  have hnbg' : (fun i => (nbg i : E)) = D.n := funext hnbg
  rw [hnbg'] at hGG
  have hrho : ρ ≤ n := by
    have := (hB7 k D.K D.F n hb.trdeg_eq).2
    rw [hb.finrank_F] at this; exact this
  have hvbar : IsCompletedRankOneValuation D.supportPrime D.ρ :=
    { ultrametric := inferInstance
      le_one := hb.norm_le_one
      ker := hb.ker_ρ
      nontrivial := (exists_norm_ne_one_iff D hb.norm_le_one).1 hb.exists_norm_ne_one
      norm_algebraMap_eq_one := hb.norm_algebraMap_eq_one
      algClosed := hb.algClosedΩ
      complete := hb.completeSpace
      dense := (dense_algebraicClosure_iff D).1 hset.dense_relAlgClosure }
  have hw' : IsWeakKummerData (localizationIn D.A D.supportPrime) D.G D.n D.rootOrder
      (RationalCharts.localizationAt (RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M) := hOeq ▸ hweakAt
  refine ⟨d, ?_⟩
  exact
    { alg := hb.isAlgebraic
      trdeg := hb.trdeg_eq
      rank := hb.finrank_F
      rank_le := hrho
      involutive := hb.F_lie_closed
      base_le := hb.A_subset_K
      base_fg := hb.A_fg
      base_normal := hb.A_isIntegrallyClosed
      base_fraction := hfracA
      centre_prime := hb.supportPrime_isPrime
      weakData := ⟨_, hw', hnorm⟩
      valuation := hvbar
      rationalRank_eq := rfl
      residueTrdeg_eq := hd
      monomials_not_mem_centre := hb.monomials_not_mem_supportPrime
      positiveValues_pos := fun γ hγ => (rationalValueGroup_eq D) ▸ hb.positiveValues_mem_divisibleValueGroup γ hγ
      divisors_mem_centre := hb.divisorEquations_mem_supportPrime
      exists_monomial_mul_root_integral := hc.1
      exists_monomial_positive_value := hc.2
      kummerGood := ⟨_, ⟨hw', hGG⟩, hnorm⟩ }

end DataMain

section DataBlind
variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem kT_fg (D : RationalCharts.UniformizationData k Ω E) (hA : D.A.FG) : D.residueField.FG := by
  classical
  obtain ⟨S, hS⟩ := hA
  have hSA : ∀ s ∈ S, s ∈ D.A := fun s hs => hS ▸ Algebra.subset_adjoin hs
  let img : Finset Ω := S.attach.image (fun s => D.ρ ⟨s.1, hSA s.1 s.2⟩)
  refine ⟨img, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [img, Finset.coe_image, Set.mem_image] at hz
    obtain ⟨s, _, rfl⟩ := hz
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [RationalCharts.UniformizationData.residueField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have hx : (x : E) ∈ Algebra.adjoin k (S : Set E) := hS.symm ▸ x.2
    suffices H : ∀ y (hy : y ∈ Algebra.adjoin k (S : Set E)),
        D.ρ ⟨y, hS ▸ hy⟩ ∈ IntermediateField.adjoin k (img : Set Ω) from H x hx
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy' =>
      apply IntermediateField.subset_adjoin
      simp only [img, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
      exact ⟨⟨y, hy'⟩, rfl⟩
    | algebraMap c =>
      have : (⟨algebraMap k E c, hS ▸ Subalgebra.algebraMap_mem _ c⟩ : D.A) = algebraMap k D.A c := rfl
      rw [this, AlgHom.commutes]
      exact IntermediateField.algebraMap_mem _ c
    | add x y hx hy ihx ihy =>
      have : (⟨x + y, hS ▸ Subalgebra.add_mem _ hx hy⟩ : D.A) = ⟨x, hS ▸ hx⟩ + ⟨y, hS ▸ hy⟩ := rfl
      rw [this, map_add]; exact IntermediateField.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy =>
      have : (⟨x * y, hS ▸ Subalgebra.mul_mem _ hx hy⟩ : D.A) = ⟨x, hS ▸ hx⟩ * ⟨y, hS ▸ hy⟩ := rfl
      rw [this, map_mul]; exact IntermediateField.mul_mem _ ihx ihy

theorem uniformizationData_of_isReductionDatum (hB : ComparisonFacts.{u}) [IsAlgClosed E] (n ρ r d : ℕ) (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (A : Subalgebra k E) (pT : Ideal A) {r' : ℕ} (m : ℕ) (G nn : Fin r' → E)
    (w0 : A →ₐ[k] Ω) (Mon : Finset A) (Pos : Finset ℝ) (Div : Finset A)
    (h : IsReductionDatum n ρ r d K F A pT m G nn w0 Mon Pos Div) :
    (RationalCharts.UniformizationData.mk K F A pT r' m G nn w0 Mon Pos Div).IsValid n ρ ∧
      (RationalCharts.UniformizationData.mk K F A pT r' m G nn w0 Mon Pos Div).StandingConventions := by
  obtain ⟨hB1, hB2, hB3, hB4, hB5a, hB5b, hB5c, hB6, hB7, hB9⟩ := hB
  set D : RationalCharts.UniformizationData k Ω E := RationalCharts.UniformizationData.mk K F A pT r' m G nn w0 Mon Pos Div with hD
  have hFfg : F.FG := (hB7 k K F n h.trdeg).1
  have hAK : (A : Set E) ⊆ K := fun x hx => h.base_le hx
  have hAfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
    intro x hx
    rw [← h.base_fraction, fractionFieldIn, IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨r0, hr, s0, hs, rfl⟩ := hx
    rw [Algebra.adjoin_eq] at hr hs
    by_cases hs0 : s0 = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [hs0]⟩
    · exact ⟨r0, hr, s0, hs, hs0, rfl⟩
  have hOK : (D.localRing : Set E) ⊆ K := localRing_subset_field D hAK
  have hfracO : fractionFieldIn D.localRing = K :=
    fractionFieldIn_eq K D.localRing hOK (fun x hx => by
      obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hAfrac x hx
      exact ⟨a, base_le_localRing D h.centre_prime ha, b, base_le_localRing D h.centre_prime hb', hb0, rfl⟩)
  have hOeq : D.localRing = localizationIn A pT := dataLocalRing_eq D h.centre_prime

  obtain ⟨Ot, hwOt, hnormOt⟩ := h.weakData
  rw [← hOeq] at hwOt
  obtain ⟨M₀, hM₀, rfl, hreg, nb, hnb, hbd⟩ := weakData_of_isWeakKummerData K D.localRing hfracO G nn m Ot hwOt
  have hm : 0 < m := hwOt.1
  have hG : ∀ i, G i ∈ D.localRing := hwOt.2.1
  have hn : ∀ i, nn i ^ m = G i := hwOt.2.2.1
  have hB1' := hB1 k E inferInstance K h.alg F h.involutive hFfg A pT hAK hAfrac h.base_normal h.centre_prime G nn m hm hG hn
  have hweak : RationalCharts.IsWeakKummerData K D.localRing G nn m := (hB1' M₀ hM₀).1 ⟨hreg, nb, hnb, hbd⟩
  have hnorm : D.IsNormalized :=
    (hB2 k Ω E D inferInstance h.alg hAK h.base_fg hAfrac h.base_normal h.centre_prime hweak M₀ hM₀).2 hnormOt

  obtain ⟨Ot', ⟨hwOt', hGG'⟩, _⟩ := h.kummerGood
  rw [← hOeq] at hwOt'
  obtain ⟨M₁, hM₁, rfl, hreg₁, nb₁, hnb₁, hbd₁⟩ := weakData_of_isWeakKummerData K D.localRing hfracO G nn m Ot' hwOt'
  have hnb₁' : (fun i => (nb₁ i : E)) = nn := funext hnb₁
  replace hGG' : IsFreeStronglyGood K F (RationalCharts.localizationAt (RationalCharts.kummerNormalization K D.localRing nn m) M₁)
      (fun i => (nb₁ i : E)) := by rw [hnb₁']; exact hGG'
  have hKle : ∀ z ∈ K, z ∈ fractionFieldIn (RationalCharts.localizationAt (RationalCharts.kummerNormalization K D.localRing nn m) M₁) :=
    le_fractionFieldIn K A _ ((base_le_localRing D h.centre_prime).trans ((le_onor K D.localRing hOK nn m).trans
      (le_localizationAt _ M₁ hM₁.ne_top))) h.base_fraction
  have hGGm := isFreeStronglyGood_of_restated_isFreeStronglyGood hB3 hB4 K F h.involutive _ nb₁ h.alg hFfg hKle (by haveI := hreg₁; infer_instance) hGG'
  have hgg : RationalCharts.IsFreeStronglyGoodAfterKummer K F D.localRing nn m := (hB1' M₁ hM₁).2 ⟨nb₁, hnb₁, hGGm⟩
  have hbase : D.IsValidWithoutGoodOrDensity n ρ :=
    { isAlgClosed := inferInstance
      isAlgebraic := h.alg
      K_fg := fractionField_fg K A h.base_fg h.base_fraction
      trdeg_eq := h.trdeg
      finrank_F := h.rank
      F_lie_closed := h.involutive
      A_subset_K := hAK
      A_fg := h.base_fg
      K_eq_fractions := hAfrac
      A_isIntegrallyClosed := h.base_normal
      supportPrime_isPrime := h.centre_prime
      isWeakKummerData := hweak
      isNormalized := hnorm
      ker_ρ := h.valuation.ker
      norm_le_one := h.valuation.le_one
      norm_algebraMap_eq_one := h.valuation.norm_algebraMap_eq_one
      exists_norm_ne_one := (exists_norm_ne_one_iff D h.valuation.le_one).2 h.valuation.nontrivial
      algClosedΩ := h.valuation.algClosed
      completeSpace := h.valuation.complete
      monomials_not_mem_supportPrime := h.monomials_not_mem_centre
      positiveValues_mem_divisibleValueGroup := fun γ hγ => (rationalValueGroup_eq D).symm ▸ h.positiveValues_pos γ hγ
      divisorEquations_mem_supportPrime := h.divisors_mem_centre }
  refine ⟨⟨{ toIsValidWithoutGoodOrDensity := hbase, isFreeStronglyGoodAfterKummer := hgg }, ?_⟩, ⟨h.exists_monomial_mul_root_integral, h.exists_monomial_positive_value⟩⟩
  exact
    { fg := kT_fg D h.base_fg
      norm_algebraMap_eq_one := h.valuation.norm_algebraMap_eq_one
      exists_norm_ne_one := (exists_norm_ne_one_iff D h.valuation.le_one).2 h.valuation.nontrivial
      isAlgClosed := h.valuation.algClosed
      completeSpace := h.valuation.complete
      dense_relAlgClosure := (dense_algebraicClosure_iff D).2 h.valuation.dense }

end DataBlind

end Foliation.Statement.Restated
