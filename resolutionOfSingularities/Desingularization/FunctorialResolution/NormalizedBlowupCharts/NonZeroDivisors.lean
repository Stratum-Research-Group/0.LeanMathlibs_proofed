import Desingularization.FunctorialResolution.NormalizedBlowupCharts.NormalStalks
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

variable {k : Type u} [Field k] {j : ℕ}

theorem exists_regular_point_off_support_in_open [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (𝔞 : Ideal Γ(W.scheme, ⊤))
    (hN : IsNormalizedTowerCenter R W 𝔞) (O : Set W.scheme) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, x ∉ (Scheme.IdealSheafData.ofIdealTop 𝔞).support ∧ x ∉ R.singularImage W := by
  classical
  have : IsReduced W.scheme := W.reduced
  have : LocallyOfFiniteType W.structureMap := W.locally_of_finite_type
  obtain ⟨N, ν, -, -, ⟨U, hUd, hUi, -⟩, hB⟩ := hN
  obtain ⟨B, b, ν', hb, hcomp, -, -, -⟩ := hB
  obtain ⟨Rg, hRg, hall⟩ := R.ok W
  obtain ⟨-, -, -, -, -, -, hRgi⟩ := hall j
  have hRgd : Dense (Rg : Set W.scheme) := by
    have h := InitialTowerRule.dense_regularLocus W.scheme W.structureMap
    convert h using 1
    ext x
    exact hRg x
  have := hUi
  have := hRgi
  have hdν : Dense (ν '' Set.univ) := Composition.dense_image_of_isIso_restrict ν U hUd dense_univ
  have hdπ : Dense ((R.T W).toBase j '' (ν '' Set.univ)) :=
    Composition.dense_image_of_isIso_restrict _ Rg hRgd hdν
  set I := Scheme.IdealSheafData.ofIdealTop 𝔞 with hI
  have hsupp : Dense ((I.support : Set W.scheme)ᶜ) := by
    have hnd := LocalBlowupTower.isNowhereDense_support_of_isEffectiveCartier hb.1
    rw [dense_iff_inter_open]
    intro O' hO' hne
    by_contra hem
    have hsub : O' ⊆ I.support := fun x hx => by
      by_contra h
      exact hem ⟨x, hx, h⟩
    obtain ⟨_, hwO, _, ⟨n, -, rfl⟩, rfl⟩ := hdπ.inter_open_nonempty O' hO' hne
    have key : b (ν' n) = (R.T W).toBase j (ν n) := by
      rw [← Scheme.Hom.comp_apply, hcomp, Scheme.Hom.comp_apply]
    have hVo : IsOpen (b ⁻¹' O') := hO'.preimage b.continuous
    have hVs : b ⁻¹' O' ⊆ ((I.comap b).support : Set B) := fun y hy =>
      Scheme.IdealSheafData.mem_support_comap.2 (hsub hy)
    have hint : b ⁻¹' O' ⊆ interior (closure ((I.comap b).support : Set B)) :=
      interior_maximal (hVs.trans subset_closure) hVo
    have h0 : interior (closure ((I.comap b).support : Set B)) = ∅ := hnd
    rw [h0] at hint
    exact hint (show b (ν' n) ∈ O' by rw [key]; exact hwO)
  have hO2 : IsOpen (O ∩ (I.support : Set W.scheme)ᶜ) := hO.inter I.support.isClosed.isOpen_compl
  have hne2 : (O ∩ (I.support : Set W.scheme)ᶜ).Nonempty := hsupp.inter_open_nonempty O hO hne
  obtain ⟨x, ⟨hxO, hxs⟩, hxr⟩ := hRgd.inter_open_nonempty _ hO2 hne2
  refine ⟨x, hxO, hxs, fun hs => ?_⟩
  have h := TowerExtension.singularImage_subset_nonRegularLocus R W hs
  rw [nonRegularLocus.eq_1] at h
  exact h ((hRg x).1 hxr)

theorem exists_nonZeroDivisor_of_dense_complement {X : Scheme.{u}} [IsAffine X] [IsReduced X] [IsLocallyNoetherian X]
    (I : Ideal Γ(X, ⊤))
    (h : ∀ O : Set X, IsOpen O → O.Nonempty →
      ∃ x ∈ O, x ∉ (Scheme.IdealSheafData.ofIdealTop I).support) :
    ∃ s ∈ I, s ∈ nonZeroDivisors Γ(X, ⊤) := by
  classical
  have : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  by_contra hcon
  push Not at hcon
  have hfin : (minimalPrimes Γ(X, ⊤)).Finite := minimalPrimes.finite_of_isNoetherianRing _
  have hcov : (I : Set Γ(X, ⊤)) ⊆ ⋃ p ∈ minimalPrimes Γ(X, ⊤), (p : Set Γ(X, ⊤)) := by
    intro s hs
    by_contra hno
    simp only [Set.mem_iUnion, not_exists] at hno
    apply hcon s hs
    rw [mem_nonZeroDivisors_iff_right]
    intro t ht
    have htp : t ∈ sInf (minimalPrimes Γ(X, ⊤)) := by
      rw [Ideal.mem_sInf]
      intro p hp
      have := Ideal.IsMinimalPrime.isPrime hp
      have h0 : s * t ∈ p := by rw [mul_comm, ht]; exact p.zero_mem
      exact ((Ideal.IsPrime.mem_or_mem inferInstance h0).resolve_left (hno p hp))
    rw [Ideal.sInf_minimalPrimes] at htp
    obtain ⟨n, hn⟩ := htp
    exact IsReduced.eq_zero t ⟨n, Ideal.mem_bot.1 hn⟩
  obtain ⟨p, hp, hIp⟩ := (Ideal.subset_union_prime_finite (f := id) hfin ⊥ ⊥
    (fun i hi _ _ => Ideal.IsMinimalPrime.isPrime hi)).1 hcov
  have hpp : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  let O : Set (PrimeSpectrum Γ(X, ⊤)) :=
    ⋂ q ∈ {q | q ∈ minimalPrimes Γ(X, ⊤) ∧ q ≠ p}, (PrimeSpectrum.zeroLocus (q : Set Γ(X, ⊤)))ᶜ
  have hOo : IsOpen O := (hfin.subset (t := {q | q ∈ minimalPrimes Γ(X, ⊤) ∧ q ≠ p}) (by intro q hq; exact hq.1)).isOpen_biInter
    (fun q _ => (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl)
  have hpO : (⟨p, hpp⟩ : PrimeSpectrum Γ(X, ⊤)) ∈ O := by
    simp only [O, Set.mem_iInter, Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    intro q hq hqp
    exact hq.2 (le_antisymm hqp (hp.2 ⟨Ideal.IsMinimalPrime.isPrime hq.1, bot_le⟩ hqp))
  obtain ⟨x₀, hx₀⟩ := X.toSpecΓ.surjective ⟨p, hpp⟩
  obtain ⟨x, hxO, hxs⟩ := h (X.toSpecΓ ⁻¹' O) (hOo.preimage X.toSpecΓ.continuous)
    ⟨x₀, show X.toSpecΓ x₀ ∈ O from hx₀ ▸ hpO⟩
  rw [BlowupTowerPositivity.mem_support_ofIdeal_top_iff] at hxs
  apply hxs
  have hxp : (X.toSpecΓ x).asIdeal.IsPrime := (X.toSpecΓ x).isPrime
  obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ (X.toSpecΓ x).asIdeal)
  by_cases hqp : q = p
  · exact hIp.trans (hqp ▸ hqx)
  · exfalso
    have hxO' : X.toSpecΓ x ∈ O := hxO
    have hq' := Set.mem_iInter₂.1 hxO' q ⟨hq, hqp⟩
    exact hq' hqx

theorem exists_nonZeroDivisor_mem_ideal [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (𝔞 : Ideal Γ(W.scheme, ⊤))
    (hN : IsNormalizedTowerCenter R W 𝔞) : ∃ s ∈ 𝔞, s ∈ nonZeroDivisors Γ(W.scheme, ⊤) := by
  have : IsReduced W.scheme := W.reduced
  have : LocallyOfFiniteType W.structureMap := W.locally_of_finite_type
  have : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  refine exists_nonZeroDivisor_of_dense_complement 𝔞 (fun O hO hne => ?_)
  obtain ⟨x, hx, h1, -⟩ := exists_regular_point_off_support_in_open R W 𝔞 hN O hO hne
  exact ⟨x, hx, h1⟩

theorem exists_nonZeroDivisor_mem_singularIdeal [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (𝔞 : Ideal Γ(W.scheme, ⊤))
    (hN : IsNormalizedTowerCenter R W 𝔞) : ∃ s ∈ singularLocusIdeal R W, s ∈ nonZeroDivisors Γ(W.scheme, ⊤) := by
  have : IsReduced W.scheme := W.reduced
  have : LocallyOfFiniteType W.structureMap := W.locally_of_finite_type
  have : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.structureMap
  refine exists_nonZeroDivisor_of_dense_complement (singularLocusIdeal R W) (fun O hO hne => ?_)
  obtain ⟨x, hx, -, h2⟩ := exists_regular_point_off_support_in_open R W 𝔞 hN O hO hne
  exact ⟨x, hx, fun h => h2 ((LocalBlowupTower.mem_support_singularIdeal_iff R W x).1 h)⟩

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
