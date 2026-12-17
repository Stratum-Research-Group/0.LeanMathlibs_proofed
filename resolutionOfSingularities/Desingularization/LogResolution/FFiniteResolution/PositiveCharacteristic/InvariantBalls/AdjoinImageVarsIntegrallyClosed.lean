import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AdjoinImageVars
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_eq_div_adjoinImageVars_of_isFractionSubalgebra (A₀ : Subalgebra k K) (i : K →ₐ[k] K') {ι : Type} (v : ι → K') (hA₀ : IsFractionSubalgebra A₀)
    (hV : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) :
    ∀ x : K', ∃ a ∈ adjoinImageVars A₀ i v, ∃ b ∈ adjoinImageVars A₀ i v, b ≠ 0 ∧ x = a / b := by
  have hcd := exists_mul_mem_adjoinImageVars A₀ i v (fun d => d ∈ A₀ ∧ d ≠ 0) ⟨A₀.one_mem, one_ne_zero⟩
    (fun a b ha hb => ⟨A₀.mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩) (fun a ha => ha.1) Set.univ
    (fun y _ => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₀ y
      exact ⟨b, ⟨hb, hb0⟩, by field_simp; exact ha⟩)
  rw [Set.image_univ] at hcd
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV]; trivial
  obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases ht0 : t = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [ht0]⟩
  obtain ⟨d₁, hd₁, h₁⟩ := hcd r hr
  obtain ⟨d₂, hd₂, h₂⟩ := hcd t ht
  have hi1 : i d₁ ≠ 0 := by simpa using hd₁.2
  have hi2 : i d₂ ≠ 0 := by simpa using hd₂.2
  refine ⟨i d₂ * (i d₁ * r), Subalgebra.mul_mem _ (map_mem_adjoinImageVars A₀ i v hd₂.1) h₁,
    i d₁ * (i d₂ * t), Subalgebra.mul_mem _ (map_mem_adjoinImageVars A₀ i v hd₁.1) h₂, by simp [hi1, hi2, ht0], ?_⟩
  field_simp

theorem isIntegrallyClosed_adjoinImageVars (A₀ : Subalgebra k K) [IsIntegrallyClosed A₀] (i : K →ₐ[k] K') {ι : Type} [Fintype ι]
    (v : ι → K') (hv : AlgebraicIndependent i.fieldRange v) : IsIntegrallyClosed (adjoinImageVars A₀ i v) := by
  haveI := isIntegrallyClosed_mvPolynomial A₀ ι
  let f : MvPolynomial ι A₀ →+* adjoinImageVars A₀ i v :=
    (evalVars A₀ i v).codRestrict (adjoinImageVars A₀ i v) (fun p => (mem_adjoinImageVars_iff_exists_evalVars A₀ i v _).2 ⟨p, rfl⟩)
  have hbij : Function.Bijective f := by
    constructor
    · intro p q h
      apply evalVars_injective A₀ i v hv
      have := congrArg (fun z : adjoinImageVars A₀ i v => (z : K')) h
      simpa [f] using this
    · rintro ⟨x, hx⟩
      obtain ⟨p, rfl⟩ := (mem_adjoinImageVars_iff_exists_evalVars A₀ i v x).1 hx
      exact ⟨p, rfl⟩
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f hbij)

theorem isNormal_of_isIntegrallyClosed (A : Subalgebra k K') [IsIntegrallyClosed A]
    (hfrac : ∀ z : K', ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) : IsNormal A := by
  haveI : IsFractionRing A K' := IsFractionRing.of_field A K' fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hz⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := K')).1 hx
  exact y.2

theorem isIntegrallyClosed_localizationAway (hB : SubalgebraSpecProperties k) (D : Subalgebra k K') [IsIntegrallyClosed D] {m : K'} (hm : m ∈ D) (hm0 : m ≠ 0) :
    IsIntegrallyClosed (localizationAway D m) := by
  have hle : D ≤ localizationAway D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra D (localizationAway D m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let M : Submonoid D := Submonoid.powers ⟨m, hm⟩
  have hM : M ≤ nonZeroDivisors D := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (fun h => hm0 (congrArg Subtype.val h)))
  have hinv : m⁻¹ ∈ localizationAway D m := Algebra.subset_adjoin (Or.inr rfl)
  haveI : _root_.IsLocalization M (localizationAway D m) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨(m⁻¹) ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
      show (((y : D) : K')) * (m⁻¹) ^ n = 1
      rw [← hn]
      simp [hm0]
    · obtain ⟨n, hn⟩ := (hB.mem_away hm hm0).1 z.2
      refine ⟨(⟨m ^ n * z, hn⟩, ⟨⟨m, hm⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : K') * (((⟨m, hm⟩ : D) ^ n : D) : K') = m ^ n * z
      simp [mul_comm]
    · have : (x : K') = y := congrArg (fun t : localizationAway D m => (t : K')) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (localizationAway D m) M hM

end

theorem isLocalizationOf_adjoinImageVars_of_mem_spec_normalization {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] (hB : SubalgebraSpecProperties k)
    (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') (hV : IsPureTranscendentalBy i v) {R : Subalgebra k K} (hR : IsPoint R)
    (E Z : Subalgebra k K') (hE : E ≤ Algebra.adjoin k (i '' (R : Set K) ∪ Set.range v ∪ Set.range fun a => (v a)⁻¹))
    (hZ : Z ∈ spec (GlobalPresentations.normalization E)) (hvZ : ∀ a, IsUnitIn Z (v a)) (hRZ : adjoinImageVars R i v ≤ Z) :
    IsLocalizationOf (adjoinImageVars R i v) Z := by
  classical
  have hp := hB.pt hR
  haveI : IsIntegrallyClosed R := hp.2.2.2.2.2.1
  haveI := isIntegrallyClosed_adjoinImageVars R i v hV.1
  have hfr := exists_eq_div_adjoinImageVars_of_isFractionSubalgebra R i v hp.2.2.1 hV.2
  set m : K' := ∏ a, v a with hmdef
  have hv0 : ∀ a, v a ≠ 0 := fun a => (hvZ a).2.1
  have hmA : m ∈ adjoinImageVars R i v := Subalgebra.prod_mem _ fun a _ => var_mem_adjoinImageVars R i v a
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
  have hAL : adjoinImageVars R i v ≤ localizationAway (adjoinImageVars R i v) m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  haveI := isIntegrallyClosed_localizationAway hB (adjoinImageVars R i v) hmA hm0
  have hLn : IsNormal (localizationAway (adjoinImageVars R i v) m) := isNormal_of_isIntegrallyClosed _ fun z => by
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfr z
    exact ⟨a, hAL ha, b, hAL hb, hb0, hz⟩
  have hEL : E ≤ localizationAway (adjoinImageVars R i v) m := by
    refine le_trans hE (Algebra.adjoin_le ?_)
    rintro z ((⟨c, hc, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hAL (map_mem_adjoinImageVars R i v hc)
    · exact hAL (var_mem_adjoinImageVars R i v a)
    · refine (hB.mem_away hmA hm0).2 ⟨1, ?_⟩
      have : m ^ 1 * (v a)⁻¹ = ∏ b ∈ Finset.univ.erase a, v b := by
        rw [pow_one, hmdef, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a)]
        field_simp [hv0 a]
      rw [this]
      exact Subalgebra.prod_mem _ fun b _ => var_mem_adjoinImageVars R i v b
  have hNL : GlobalPresentations.normalization E ≤ localizationAway (adjoinImageVars R i v) m := normalization_le_of_isNormal hLn hEL
  have hmZ : IsUnitIn Z m := by
    refine ⟨Subalgebra.prod_mem _ fun a _ => (hvZ a).1, hm0, ?_⟩
    rw [hmdef, ← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ fun a _ => (hvZ a).2.2
  refine ⟨hRZ, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := ((hB.spec_iff.1 hZ).2).2 x hx
  obtain ⟨n₁, h₁⟩ := (hB.mem_away hmA hm0).1 (hNL ha)
  obtain ⟨n₂, h₂⟩ := (hB.mem_away hmA hm0).1 (hNL hb)
  refine ⟨m ^ n₂ * (m ^ n₁ * a), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hmA _) h₁,
    m ^ n₁ * (m ^ n₂ * b), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hmA _) h₂, ?_, ?_⟩
  · have hpow : ∀ n : ℕ, IsUnitIn Z (m ^ n) := fun n =>
      ⟨Subalgebra.pow_mem _ hmZ.1 _, pow_ne_zero _ hm0, by rw [← inv_pow]; exact Subalgebra.pow_mem _ hmZ.2.2 _⟩
    refine ⟨Z.mul_mem (hpow n₁).1 (Z.mul_mem (hpow n₂).1 hbU.1),
      mul_ne_zero (hpow n₁).2.1 (mul_ne_zero (hpow n₂).2.1 hbU.2.1), ?_⟩
    rw [mul_inv, mul_inv]
    exact Z.mul_mem (hpow n₁).2.2 (Z.mul_mem (hpow n₂).2.2 hbU.2.2)
  · have hb0 := hbU.2.1
    field_simp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
