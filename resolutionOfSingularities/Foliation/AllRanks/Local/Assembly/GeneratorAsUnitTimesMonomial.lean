import Foliation.AllRanks.Local.Assembly.CentresOfPointsAndValues
import Foliation.AllRanks.Local.Assembly.DerivedFactsOsharp

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {n ρ : ℕ} {D : UniformizationData k Ω E}

theorem boundaryRoot_ne_zero (hV : D.IsValidWithoutGoodOrDensity n ρ) (i : Fin D.numBoundary) : D.n i ≠ 0 := by
  obtain ⟨_, _, _, hM⟩ := hV.isWeakKummerData
  obtain ⟨M, hM'⟩ := Ideal.exists_maximal (kummerNormalization D.K D.localRing D.n D.rootOrder)
  obtain ⟨hreg, nb, hnb, hb⟩ := hM M hM'
  have := Slicing.isPartOfRegularSystem_apply_ne_zero nb hb i
  intro h0; apply this
  apply Subtype.ext; simp [hnb i, h0]

theorem exists_eq_div_of_mem_K (hV : D.IsValidWithoutGoodOrDensity n ρ) : ∀ x ∈ D.K, ∃ a ∈ D.localRing, ∃ b ∈ D.localRing, b ≠ 0 ∧ x = a / b := by
  intro x hx
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hV.K_eq_fractions x hx
  exact ⟨a, Slicing.mem_localizationAt_of_mem D.A hV.supportPrime_isPrime ⟨a, ha⟩, b,
    Slicing.mem_localizationAt_of_mem D.A hV.supportPrime_isPrime ⟨b, hb⟩, hb0, rfl⟩

theorem exists_generator_eq_ratio_mul_monomial [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {fπ : E} (hfK : fπ ∈ D.K) (hf0 : fπ ≠ 0) (a : Fin D.numBoundary → ℕ)
    (hM : ∀ M : Ideal (kummerNormalization D.K D.localRing D.n D.rootOrder), M.IsMaximal →
      ∃ w ∈ localizationAt (kummerNormalization D.K D.localRing D.n D.rootOrder) M, w⁻¹ ∈ localizationAt (kummerNormalization D.K D.localRing D.n D.rootOrder) M ∧ fπ = w * ∏ i, D.n i ^ a i) :
    ∃ x y : D.A, x ∉ D.supportPrime ∧ y ∉ D.supportPrime ∧ fπ = (x : E) / (y : E) * ∏ i, D.n i ^ a i := by
  have hn0 := boundaryRoot_ne_zero hV
  set P := ∏ i, D.n i ^ a i with hPdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hn0 i)
  set v := fπ / P with hvdef
  have hv0 : v ≠ 0 := div_ne_zero hf0 hP0
  have hvM : ∀ M : Ideal (kummerNormalization D.K D.localRing D.n D.rootOrder), M.IsMaximal →
      v ∈ localizationAt (kummerNormalization D.K D.localRing D.n D.rootOrder) M ∧ v⁻¹ ∈ localizationAt (kummerNormalization D.K D.localRing D.n D.rootOrder) M := by
    intro M hM'
    obtain ⟨w, hw, hw', he⟩ := hM M hM'
    have : v = w := by rw [hvdef, he, mul_div_cancel_right₀ _ hP0]
    rw [this]; exact ⟨hw, hw'⟩
  have hvOn : v ∈ kummerNormalization D.K D.localRing D.n D.rootOrder := mem_of_forall_maximal_localizationAt _ fun M hM' => (hvM M hM').1
  have hvOn' : v⁻¹ ∈ kummerNormalization D.K D.localRing D.n D.rootOrder := mem_of_forall_maximal_localizationAt _ fun M hM' => (hvM M hM').2
  have hKn : ∀ z ∈ D.K, z ∈ D.adjoinBoundary := fun z hz => by
    show z ∈ (IntermediateField.adjoin D.K (Set.range D.n)).restrictScalars k
    rw [IntermediateField.mem_restrictScalars]
    exact (IntermediateField.adjoin D.K (Set.range D.n)).algebraMap_mem (⟨z, hz⟩ : D.K)
  have hnKn : ∀ i, D.n i ∈ D.adjoinBoundary := fun i => by
    show D.n i ∈ (IntermediateField.adjoin D.K (Set.range D.n)).restrictScalars k
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hPKn : P ∈ D.adjoinBoundary := prod_mem fun i _ => pow_mem (hnKn i) _
  have hvKn : v ∈ D.adjoinBoundary := D.adjoinBoundary.div_mem (hKn _ hfK) hPKn
  have hvKn' : v⁻¹ ∈ D.adjoinBoundary := D.adjoinBoundary.inv_mem hvKn
  have hvS : v ∈ D.boundaryNormalization := ⟨hvOn.1, hvKn⟩
  have hvS' : v⁻¹ ∈ D.boundaryNormalization := ⟨hvOn'.1, hvKn'⟩
  have hform : fπ * ∏ i, D.n i ^ (-(a i : ℤ)) = v := by
    rw [hvdef, div_eq_mul_inv, hPdef, ← Finset.prod_inv_distrib]
    congr 1; refine Finset.prod_congr rfl fun i _ => ?_
    rw [zpow_neg, zpow_natCast]
  have hmem : fπ * ∏ i, D.n i ^ (-(a i : ℤ)) ∈ D.boundaryNormalization := hform ▸ hvS
  have hunit : IsUnit (⟨_, hmem⟩ : D.boundaryNormalization) := by
    refine IsUnit.of_mul_eq_one (⟨v⁻¹, hvS'⟩ : D.boundaryNormalization) (Subtype.ext ?_)
    show (fπ * ∏ i, D.n i ^ (-(a i : ℤ))) * v⁻¹ = 1
    rw [hform, mul_inv_cancel₀ hv0]
  have hvK : v ∈ D.K := hform ▸ TowerCharts.mem_K_of_isHomogeneous_of_isUnit_boundaryNormalization hV hfK _ hmem hunit
  have hvK' : v⁻¹ ∈ D.K := D.K.inv_mem hvK
  obtain ⟨-, hic, -⟩ := O_noetherian_integrallyClosed_essFiniteType hV
  have hOK := O_le_K_of_isValidWithoutGoodOrDensity hV
  have hvO : v ∈ D.localRing := mem_of_isIntegral_of_integrallyClosed D.K D.localRing hOK (exists_eq_div_of_mem_K hV) hvK hvOn.1
  have hvO' : v⁻¹ ∈ D.localRing := mem_of_isIntegral_of_integrallyClosed D.K D.localRing hOK (exists_eq_div_of_mem_K hV) hvK' hvOn'.1
  obtain ⟨x, y, hy, hxy⟩ := (Slicing.mem_localizationAt_iff D.A D.supportPrime hV.supportPrime_isPrime v).1 hvO
  obtain ⟨x', y', hy', hxy'⟩ := (Slicing.mem_localizationAt_iff D.A D.supportPrime hV.supportPrime_isPrime v⁻¹).1 hvO'
  have hy0 := coe_ne_zero_of_not_mem_supportPrime hV hy
  have hy0' := coe_ne_zero_of_not_mem_supportPrime hV hy'
  have hx : x ∉ D.supportPrime := by
    intro hxp
    have e1 : (x : E) * x' = (y : E) * y' := by
      have h0 : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0
      have h1 : ((x : E) / y) * ((x' : E) / y') = 1 := by rw [← hxy, ← hxy']; exact h0
      field_simp at h1
      linear_combination h1
    have e2 : x * x' = y * y' := Subtype.ext (by simpa using e1)
    have : y * y' ∈ D.supportPrime := e2 ▸ D.supportPrime.mul_mem_right x' hxp
    rcases hV.supportPrime_isPrime.mem_or_mem this with h | h
    · exact hy h
    · exact hy' h
  refine ⟨x, y, hx, hy, ?_⟩
  rw [← hxy, hvdef, div_mul_cancel₀ _ hP0]

theorem one_le_exponent_of_mem_monomialIdeal (C : RationalChart D) (hR : C.IsOfRationalType) (hsg : ∀ i, C.sigmaE i ≠ 0) (U : C.R) (hU : IsUnit U)
    (c : Fin C.r → ℤ) (a : Fin D.numBoundary → ℕ) (g : C.R)
    (h : (U : E) * C.laurentMonomial c * ∏ i, C.sigmaE i ^ a i = (∏ i, C.xPrimeE i) * (g : E)) (j : Fin C.r) : 1 ≤ c j := by
  obtain ⟨hC, hA, -, -, -⟩ := hR
  have hxpE0 : ∀ l, C.xPrimeE l ≠ 0 := fun l h0 => hA.2.2.2.1 l (by
    have : C.monomialParam l = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hxp0 : ∀ l, C.monomialParam l ≠ 0 := fun l h0 => hxpE0 l (by simp [RationalChart.xPrimeE, h0])
  have hsg0 : ∀ i, C.boundaryParam i ≠ 0 := fun i h0 => hsg i (by simp [RationalChart.sigmaE, h0])
  by_contra hcj
  have hcj' : c j ≤ 0 := by omega
  let cp : Fin C.r → ℕ := fun l => (c l).toNat
  let dm : Fin C.r → ℕ := fun l => (-c l).toNat
  have hc : ∀ l, c l = (cp l : ℤ) - (dm l : ℤ) := fun l => by simp only [cp, dm]; omega
  have hcpj : cp j = 0 := by simp only [cp]; omega
  have hxmonZ : C.laurentMonomial c = (∏ l, C.xPrimeE l ^ cp l) / ∏ l, C.xPrimeE l ^ dm l := by
    unfold RationalChart.laurentMonomial
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hc l]
    show C.xPrimeE l ^ ((cp l : ℤ) - (dm l : ℤ)) = _
    rw [zpow_sub₀ (hxpE0 l), zpow_natCast, zpow_natCast]
  have hdm0 : (∏ l, C.xPrimeE l ^ dm l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hxpE0 l)
  have hE : (U : E) * (∏ l, C.xPrimeE l ^ cp l) * ∏ i, C.sigmaE i ^ a i =
      (∏ i, C.xPrimeE i) * (g : E) * ∏ l, C.xPrimeE l ^ dm l := by
    rw [hxmonZ] at h
    have := congrArg (· * ∏ l, C.xPrimeE l ^ dm l) h
    rw [← this]; field_simp
  have hRR : U * (∏ l, C.monomialParam l ^ cp l) * ∏ i, C.boundaryParam i ^ a i = (∏ l, C.monomialParam l) * g * ∏ l, C.monomialParam l ^ dm l := by
    apply Subtype.ext
    simpa [RationalChart.xPrimeE, RationalChart.sigmaE] using hE
  obtain ⟨hκ, hH, hvars, -, huniv⟩ := hC.isHenselizationAtOrigin
  haveI := hH
  letI : Algebra C.κ C.R := RingHom.toAlgebra
    { toFun := fun c => ⟨(c : E), hκ _ c.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  classical
  let b : (Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) → C.R := fun v => if v = Sum.inl j then 0 else C.vars v
  have hb : ∀ v, b v ∈ maximalIdeal C.R := by
    intro v; simp only [b]; split_ifs
    · exact Ideal.zero_mem _
    · exact hvars v
  obtain ⟨ψ, ⟨-, hψv⟩, -⟩ := huniv C.R b hb
  have hψx : ∀ l, ψ (C.monomialParam l) = if l = j then 0 else C.monomialParam l := by
    intro l
    have := hψv (Sum.inl l)
    simp only [b, Sum.inl.injEq] at this
    exact this
  have hψs : ∀ i, ψ (C.boundaryParam i) = C.boundaryParam i := by
    intro i
    have := hψv (Sum.inr (Sum.inl i))
    simp only [b] at this
    exact this
  have h2 := congrArg ψ hRR
  simp only [map_mul, map_prod, map_pow, hψs] at h2
  have hz : ∏ l, ψ (C.monomialParam l) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hψx j, if_pos rfl])
  rw [hz, zero_mul, zero_mul] at h2
  have hne : ψ U * (∏ l, ψ (C.monomialParam l) ^ cp l) * ∏ i, C.boundaryParam i ^ a i ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (hU.map ψ).ne_zero ?_) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hsg0 i))
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    by_cases hl : l = j
    · subst hl; rw [hcpj, pow_zero]; exact one_ne_zero
    · rw [hψx l, if_neg hl]; exact pow_ne_zero _ (hxp0 l)
  exact hne h2

end Foliation.AllRanks.Local.Assembly
