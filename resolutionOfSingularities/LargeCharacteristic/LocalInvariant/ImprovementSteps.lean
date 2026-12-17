import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.FiniteAlgebraRoots
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.LocalInvariant.ImprovementProjection
import LargeCharacteristic.LocalInvariant.ImprovementCharpoly

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped TensorProduct

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem improvement_eval₂_eq_zero (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    {P : Polynomial (MvPowerSeries (Fin n) (ResidueField D))}
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
      projectionCharpoly D φ x) : P.eval₂ φ x = 0 := by
  classical
  let V := MvPowerSeries (Fin n) (ResidueField D)
  let K := FractionRing V
  let _ := φ.toAlgebra
  have hfin : Module.Finite V D := hφ.finite
  have : IsNoetherianRing D := hD.isNoetherianRing
  obtain ⟨n₀, ψ, hψ, htfψ⟩ := hD.exists_projection
  have htf : IsTorsionFreeVia D φ := unmixed_isTorsionFreeVia hψ htfψ hφ
  have hχ : projectionCharpoly D φ x = genericCharpoly V D x := by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  have hloc : IsLocalizedModule (nonZeroDivisors V) (TensorProduct.mk V K D 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors V) K (TensorProduct.mk V K D 1)).mpr
      (TensorProduct.isBaseChange V D K)
  have h0 : (Algebra.TensorProduct.includeRight : D →ₐ[V] K ⊗[V] D) (Polynomial.aeval x P) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, Algebra.TensorProduct.includeRight_apply,
      ← Polynomial.aeval_map_algebraMap K, hP, hχ, aeval_genericCharpoly]
  have h1 : TensorProduct.mk V K D 1 (Polynomial.aeval x P) = 0 := h0
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors V) _).mp h1
  have hs0 : (s : V) ≠ 0 := nonZeroDivisors.coe_ne_zero s
  have h2 : φ s * Polynomial.aeval x P = 0 := hs
  rcases htf _ _ h2 with h | h
  · exact absurd h hs0
  · exact h

theorem improvement_hom_ext {k : Type*} [Field k] {N : ℕ} {S : Type*} [CommRing S] (I : Ideal S)
    [IsAdicComplete I S] (Φ₁ Φ₂ : MvPowerSeries (Fin N) k →+* S)
    (hC : Φ₁.comp MvPowerSeries.C = Φ₂.comp MvPowerSeries.C)
    (hX : ∀ s, Φ₁ (MvPowerSeries.X s) = Φ₂ (MvPowerSeries.X s))
    (hI : ∀ s, Φ₁ (MvPowerSeries.X s) ∈ I) : Φ₁ = Φ₂ := by
  have hpow : ∀ Φ : MvPowerSeries (Fin N) k →+* S, (∀ s, Φ (MvPowerSeries.X s) ∈ I) →
      ∀ M : ℕ, (seriesMaximalIdeal (Fin N) k ^ M).map Φ ≤ I ^ M := by
    intro Φ hΦ M
    rw [Ideal.map_pow, seriesMaximalIdeal_eq, mvPowerSeries_maximalIdeal_eq, Ideal.map_span]
    refine Ideal.pow_right_mono ?_ M
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact hΦ s
  obtain ⟨Φ, -, huniq⟩ := substitution_existsUnique (Φ₁.comp MvPowerSeries.C) I
    (fun s => Φ₁ (MvPowerSeries.X s)) hI
  have h1 := huniq Φ₁ ⟨rfl, fun _ => rfl, hpow Φ₁ hI⟩
  have h2 := huniq Φ₂ ⟨hC.symm, fun s => (hX s).symm, hpow Φ₂ fun s => hX s ▸ hI s⟩
  rw [h1, h2]

theorem improvement_maximalIdeal_le_radical {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) :
    maximalIdeal D ≤ (projectionIdeal D φ).radical := by
  let _ := φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.finite
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun q hq => ?_
  obtain ⟨hJq, hqp⟩ := hq
  have hmV : maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) ≤ q.comap φ := by
    rw [mvPowerSeries_maximalIdeal_eq, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hJq (Ideal.subset_span ⟨j, rfl⟩)
  have hne : q.comap φ ≠ ⊤ := (Ideal.comap_isPrime φ q).ne_top
  have heq := (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le hne hmV
  have hcmax : (q.comap (algebraMap (MvPowerSeries (Fin n) (ResidueField D)) D)).IsMaximal := by
    show (q.comap φ).IsMaximal
    rw [← heq]
    exact IsLocalRing.maximalIdeal.isMaximal _
  have hqmax : q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under q hcmax
  exact (IsLocalRing.eq_maximalIdeal hqmax).ge

theorem improvement_coeff_mem_of_mem_maximalIdeal {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    (hx : x ∈ maximalIdeal D) {P : Polynomial (MvPowerSeries (Fin n) (ResidueField D))}
    (hP : P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
      projectionCharpoly D φ x) :
    ∀ i < projectionRank D φ, P.coeff i ∈ seriesMaximalIdeal (Fin n) (ResidueField D) := by
  classical
  let V := MvPowerSeries (Fin n) (ResidueField D)
  let _ := φ.toAlgebra
  have hfin : Module.Finite V D := hφ.finite
  have : IsIntegrallyClosed V := mvPowerSeries_isIntegrallyClosed (k := ResidueField D) (Fin n)
  have hχ : projectionCharpoly D φ x = genericCharpoly V D x := by
    unfold projectionCharpoly
    rw [dif_pos hfin]
  let Ω := AlgebraicClosure (ResidueField D)
  let r : V →+* Ω := (algebraMap (ResidueField D) Ω).comp MvPowerSeries.constantCoeff
  obtain ⟨S, m, τ, -, -, hsum, hτ, hspec⟩ := genericCharpoly_specialize (R := V) (E := D) r
  have hPr := (hspec x P (hP.trans hχ)).2
  have hτx : ∀ g, τ g x = 0 := by
    intro g
    obtain ⟨k, hk⟩ := improvement_maximalIdeal_le_radical hφ hx
    have h1 : τ g (x ^ k) ∈ (projectionIdeal D φ).map (τ g) := Ideal.mem_map_of_mem _ hk
    have h2 : (projectionIdeal D φ).map (τ g) = ⊥ := by
      rw [projectionIdeal, Ideal.map_span, Ideal.span_eq_bot]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      have := RingHom.congr_fun (hτ g) (MvPowerSeries.X j)
      simp only [RingHom.comp_apply] at this
      show τ g (φ (MvPowerSeries.X j)) = 0
      rw [show φ (MvPowerSeries.X j) = algebraMap V D (MvPowerSeries.X j) from rfl, this]
      simp only [r, RingHom.comp_apply]
      rw [MvPowerSeries.constantCoeff_X, map_zero]
    rw [h2, Ideal.mem_bot, map_pow] at h1
    exact pow_eq_zero_iff'.mp h1 |>.1
  have hPX : P.map r = Polynomial.X ^ projectionRank D φ := by
    rw [hPr]
    simp only [hτx, map_zero, sub_zero]
    rw [Finset.prod_pow_eq_pow_sum, hsum]
    rfl
  intro i hi
  have hc := congrArg (fun Q => Q.coeff i) hPX
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, hi.ne, if_false] at hc
  rw [mem_seriesMaximalIdeal]
  exact (algebraMap (ResidueField D) Ω).injective (by simpa [r] using hc)

def improvementLastEquiv (k : Type*) [Field k] (n : ℕ) :
    MvPowerSeries (Fin (n + 1)) k ≃ₐ[k] PowerSeries (MvPowerSeries (Fin n) k) :=
  (MvPowerSeries.renameEquiv k (finSuccEquivLast (n := n))).trans
    (MvPowerSeries.optionEquivLeft (Fin n) k)

def improvementSubst (hD : IsClassDD D) {N : ℕ} (ι : ResidueField D →+* D) (y : Fin N → D)
    (hy : ∀ s, y s ∈ maximalIdeal D) : MvPowerSeries (Fin N) (ResidueField D) →+* D :=
  haveI := hD.isAdicComplete
  (substitution_existsUnique ι (maximalIdeal D) y hy).exists.choose

theorem improvementSubst_comp_C (hD : IsClassDD D) {N : ℕ} (ι : ResidueField D →+* D)
    (y : Fin N → D) (hy : ∀ s, y s ∈ maximalIdeal D) :
    (improvementSubst hD ι y hy).comp MvPowerSeries.C = ι :=
  haveI := hD.isAdicComplete
  (substitution_existsUnique ι (maximalIdeal D) y hy).exists.choose_spec.1

theorem improvementSubst_X (hD : IsClassDD D) {N : ℕ} (ι : ResidueField D →+* D)
    (y : Fin N → D) (hy : ∀ s, y s ∈ maximalIdeal D) (s : Fin N) :
    improvementSubst hD ι y hy (MvPowerSeries.X s) = y s :=
  haveI := hD.isAdicComplete
  (substitution_existsUnique ι (maximalIdeal D) y hy).exists.choose_spec.2.1 s

theorem improvement_newVar_mem {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}
    (hφ : IsProjection D φ) {x : D} (hx : x ∈ maximalIdeal D) (c : Fin n → ResidueField D) (j : Fin n) :
    φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c j)) * x ∈ maximalIdeal D := by
  have : IsLocalHom φ := hφ.isLocalHom
  have hX : (MvPowerSeries.X j : MvPowerSeries (Fin n) (ResidueField D)) ∈
      maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) :=
    seriesMaximalIdeal_eq (σ := Fin n) (k := ResidueField D) ▸ X_mem_seriesMaximalIdeal j
  exact Ideal.sub_mem _ (map_nonunit φ _ hX) (Ideal.mul_mem_left _ _ hx)

theorem improvement_order_lt {k : Type*} [Field k] {n : ℕ} {P : Polynomial (MvPowerSeries (Fin n) k)}
    {ρ l : ℕ} (_hPd : P.natDegree = ρ) (_hl1 : 1 ≤ l) (hl : l ≤ ρ)
    (hord : seriesOrder (P.coeff (ρ - l)) < (l : ℕ∞)) :
    ((improvementLastEquiv k n).symm (P : PowerSeries (MvPowerSeries (Fin n) k))).order <
      (ρ : ℕ∞) := by
  classical
  have ha0 : P.coeff (ρ - l) ≠ 0 := by
    intro h
    rw [h] at hord
    simp [seriesOrder] at hord
  obtain ⟨β, hβ, hβdeg⟩ := MvPowerSeries.exists_coeff_ne_zero_and_order
    (MvPowerSeries.ne_zero_iff_order_finite.mp ha0)
  let e : Fin (n + 1) ≃ Option (Fin n) := finSuccEquivLast (n := n)
  let y : Option (Fin n) →₀ ℕ := β.optionElim (ρ - l)
  let z : Fin (n + 1) →₀ ℕ := Finsupp.equivMapDomain e.symm y
  have hz : Finsupp.embDomain e.toEmbedding z = y := by
    ext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [show e j = e.toEmbedding j from rfl, Finsupp.embDomain_apply_self]
    simp [z]
  have hE : MvPowerSeries.optionEquivLeft (Fin n) k (MvPowerSeries.renameEquiv k e
      ((improvementLastEquiv k n).symm (P : PowerSeries (MvPowerSeries (Fin n) k)))) =
        (P : PowerSeries (MvPowerSeries (Fin n) k)) :=
    (improvementLastEquiv k n).apply_symm_apply (P : PowerSeries (MvPowerSeries (Fin n) k))
  have hcoeff : MvPowerSeries.coeff z ((improvementLastEquiv k n).symm
      (P : PowerSeries (MvPowerSeries (Fin n) k))) = MvPowerSeries.coeff β (P.coeff (ρ - l)) := by
    have h1 := MvPowerSeries.coeff_coeff_optionEquivLeft (MvPowerSeries.renameEquiv k e
      ((improvementLastEquiv k n).symm (P : PowerSeries (MvPowerSeries (Fin n) k)))) (ρ - l) β
    rw [hE, Polynomial.coeff_coe] at h1
    rw [h1, show Finsupp.optionElim (ρ - l) β = y from rfl, ← hz]
    exact (MvPowerSeries.coeff_embDomain_rename e.toEmbedding _ z).symm
  have hne : MvPowerSeries.coeff z ((improvementLastEquiv k n).symm
      (P : PowerSeries (MvPowerSeries (Fin n) k))) ≠ 0 := by
    rw [hcoeff]
    exact hβ
  have hle := MvPowerSeries.order_le hne
  have hdeg : Finsupp.degree z = (ρ - l) + Finsupp.degree β := by
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
    have hz' : ∀ i, z i = y (e i) := fun i => by
      simp only [z, Finsupp.equivMapDomain_apply, Equiv.symm_symm]
    simp only [hz']
    rw [Equiv.sum_comp e (fun o => y o), Fintype.sum_option]
    simp [y]
  have hβl : Finsupp.degree β < l := by
    have h2 : ((Finsupp.degree β : ℕ) : ℕ∞) < l := by
      rw [hβdeg]
      exact hord
    exact_mod_cast h2
  calc _ ≤ ((Finsupp.degree z : ℕ) : ℕ∞) := hle
    _ < (ρ : ℕ∞) := by
      rw [hdeg]
      exact_mod_cast (by omega)

theorem improvementLastEquiv_X_castSucc (k : Type*) [Field k] (n : ℕ) (j : Fin n) :
    improvementLastEquiv k n (MvPowerSeries.X (Fin.castSucc j)) =
      PowerSeries.C (MvPowerSeries.X j) := by
  simp [improvementLastEquiv, MvPowerSeries.renameEquiv, MvPowerSeries.optionEquivLeft_X_some]

theorem improvementLastEquiv_X_last (k : Type*) [Field k] (n : ℕ) :
    improvementLastEquiv k n (MvPowerSeries.X (Fin.last n)) = PowerSeries.X := by
  simp [improvementLastEquiv, MvPowerSeries.renameEquiv, MvPowerSeries.optionEquivLeft_X_none]

theorem improvementLastEquiv_constantCoeff_coeff (k : Type*) [Field k] (n m : ℕ)
    (p : MvPowerSeries (Fin (n + 1)) k) :
    MvPowerSeries.constantCoeff (PowerSeries.coeff m (improvementLastEquiv k n p)) =
      MvPowerSeries.coeff (Finsupp.single (Fin.last n) m) p := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, improvementLastEquiv,
    AlgEquiv.trans_apply, MvPowerSeries.coeff_coeff_optionEquivLeft, Finsupp.optionElim_zero]
  have h1 : (Finsupp.single none m : Option (Fin n) →₀ ℕ) =
      Finsupp.embDomain (finSuccEquivLast (n := n)).toEmbedding
        (Finsupp.single (Fin.last n) m) := by
    rw [Finsupp.embDomain_single, Equiv.coe_toEmbedding, finSuccEquivLast_last]
  rw [h1]
  exact MvPowerSeries.coeff_embDomain_rename _ p _

theorem improvement_pow_mem_span (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    (hx : x ∈ maximalIdeal D) {P : Polynomial (MvPowerSeries (Fin n) (ResidueField D))}
    (hPx : P.eval₂ φ x = 0) (c : Fin (n + 1) → ResidueField D) {d : ℕ}
    (hlow : ∀ m < d, MvPowerSeries.coeff (Finsupp.single (Fin.last n) m)
      (MvPowerSeries.subst (fun i => if i = Fin.last n then
          (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D))
        else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n))
        ((improvementLastEquiv (ResidueField D) n).symm
          (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) = 0)
    (hd : MvPowerSeries.coeff (Finsupp.single (Fin.last n) d)
      (MvPowerSeries.subst (fun i => if i = Fin.last n then
          (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D))
        else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n))
        ((improvementLastEquiv (ResidueField D) n).symm
          (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) ≠ 0) :
    x ^ d ∈ Ideal.span (Set.range fun j : Fin n =>
      φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c (Fin.castSucc j))) * x) := by
  classical
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have : IsLocalHom φ := hφ.isLocalHom
  let E := improvementLastEquiv (ResidueField D) n
  let ι : ResidueField D →+* D := φ.comp MvPowerSeries.C
  let T := Ideal.span (Set.range fun j : Fin n =>
      φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c (Fin.castSucc j))) * x)
  have hXm : ∀ j : Fin n, φ (MvPowerSeries.X j) ∈ maximalIdeal D := fun j => by
    have hX : (MvPowerSeries.X j : MvPowerSeries (Fin n) (ResidueField D)) ∈
        maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) :=
      seriesMaximalIdeal_eq (σ := Fin n) (k := ResidueField D) ▸ X_mem_seriesMaximalIdeal j
    exact map_nonunit φ _ hX
  let yΦ : Fin (n + 1) → D := Fin.lastCases x fun j => φ (MvPowerSeries.X j)
  have hyΦ : ∀ i, yΦ i ∈ maximalIdeal D := fun i => by
    induction i using Fin.lastCases with
    | last => simpa [yΦ] using hx
    | cast j => simpa [yΦ] using hXm j
  let yΨ : Fin (n + 1) → D := Fin.lastCases x fun j =>
    φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c (Fin.castSucc j))) * x
  have hyΨ : ∀ i, yΨ i ∈ maximalIdeal D := fun i => by
    induction i using Fin.lastCases with
    | last => simpa [yΨ] using hx
    | cast j => simpa [yΨ] using improvement_newVar_mem hφ hx (c ∘ Fin.castSucc) j
  let Φ := improvementSubst hD ι yΦ hyΦ
  let Ψ := improvementSubst hD ι yΨ hyΨ
  have hΦC : ∀ a, Φ (MvPowerSeries.C a) = ι a := fun a =>
    RingHom.congr_fun (improvementSubst_comp_C hD ι yΦ hyΦ) a
  have hΨC : ∀ a, Ψ (MvPowerSeries.C a) = ι a := fun a =>
    RingHom.congr_fun (improvementSubst_comp_C hD ι yΨ hyΨ) a
  have hΦX : ∀ i, Φ (MvPowerSeries.X i) = yΦ i := improvementSubst_X hD ι yΦ hyΦ
  have hΨX : ∀ i, Ψ (MvPowerSeries.X i) = yΨ i := improvementSubst_X hD ι yΨ hyΨ
  let s : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) (ResidueField D) := fun i =>
    if i = Fin.last n then MvPowerSeries.X i
    else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n)
  have hs : MvPowerSeries.HasSubst s := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    by_cases hi : i = Fin.last n <;> simp [s, hi]
  let S := MvPowerSeries.substAlgHom (R := ResidueField D) hs
  have hSC : ∀ a, S (MvPowerSeries.C a) = MvPowerSeries.C a := fun a => S.commutes a
  have hSX : ∀ i, S (MvPowerSeries.X i) = s i := fun i => MvPowerSeries.substAlgHom_X hs i
  have hcomp : ∀ i, Ψ (S (MvPowerSeries.X i)) = Φ (MvPowerSeries.X i) := fun i => by
    rw [hSX, hΦX]
    induction i using Fin.lastCases with
    | last => simp [s, hΨX, yΨ, yΦ]
    | cast j =>
      have hne : Fin.castSucc j ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      simp only [s, if_neg hne, map_add, map_mul, hΨX, hΨC, yΨ, yΦ, Fin.lastCases_castSucc,
        Fin.lastCases_last, ι, RingHom.comp_apply]
      ring
  have hΨS : Ψ.comp (S : MvPowerSeries (Fin (n + 1)) (ResidueField D) →+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D)) = Φ := by
    refine improvement_hom_ext (maximalIdeal D) _ _ ?_ (fun i => hcomp i) (fun i => ?_)
    · ext a
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hSC, hΨC, hΦC]
    · show Ψ (S (MvPowerSeries.X i)) ∈ maximalIdeal D
      rw [hcomp, hΦX]
      exact hyΦ i
  have hEsymmC : ∀ j : Fin n, E.symm (PowerSeries.C (MvPowerSeries.X j)) =
      MvPowerSeries.X (Fin.castSucc j) := fun j =>
    E.symm_apply_eq.mpr (improvementLastEquiv_X_castSucc _ _ j).symm
  have hEsymmX : E.symm PowerSeries.X = MvPowerSeries.X (Fin.last n) :=
    E.symm_apply_eq.mpr (improvementLastEquiv_X_last _ _).symm
  have hV : (Φ.comp (E.symm : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) →+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D))).comp PowerSeries.C = φ := by
    refine improvement_hom_ext (maximalIdeal D) _ _ ?_ (fun j => ?_) (fun j => ?_)
    · ext a
      have h1 : E.symm (PowerSeries.C (MvPowerSeries.C a)) = MvPowerSeries.C a := by
        have h := E.symm.commutes a
        simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
        exact h
      simp only [RingHom.comp_apply, RingHom.coe_coe, h1, hΦC, ι]
    · simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmC, hΦX, yΦ, Fin.lastCases_castSucc]
    · simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmC, hΦX, yΦ, Fin.lastCases_castSucc]
      exact hXm j
  have hpoly : (Φ.comp (E.symm : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) →+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D))).comp
        (Polynomial.coeToPowerSeries.ringHom) = Polynomial.eval₂RingHom φ x := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact RingHom.congr_fun hV a
    · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.coe_coe, hEsymmX, hΦX, yΦ,
        Fin.lastCases_last]
  have hΦP : Φ (E.symm (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))) = 0 := by
    have h1 := RingHom.congr_fun hpoly P
    simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_eval₂RingHom, RingHom.coe_coe] at h1
    rw [h1, hPx]
  have hΨF : Ψ (S (E.symm (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) = 0 := by
    have h1 := RingHom.congr_fun hΨS (E.symm (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom] at h1
    rw [h1, hΦP]
  have hSsubst : ∀ f, S f = MvPowerSeries.subst s f := fun f => by
    rw [show (S : _ → _) = MvPowerSeries.subst s from MvPowerSeries.coe_substAlgHom hs]
  let G := E (S (E.symm (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))))
  let f0 : MvPowerSeries (Fin n) (ResidueField D) →+* MvPowerSeries (Fin n) (ResidueField D) :=
    MvPowerSeries.C.comp MvPowerSeries.constantCoeff
  let G₀ := PowerSeries.map f0 G
  have hcG : ∀ m, MvPowerSeries.constantCoeff (PowerSeries.coeff m G) =
      MvPowerSeries.coeff (Finsupp.single (Fin.last n) m)
        (MvPowerSeries.subst s ((improvementLastEquiv (ResidueField D) n).symm
          (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) := fun m => by
    rw [improvementLastEquiv_constantCoeff_coeff, hSsubst]
  have hG₀dvd : PowerSeries.X ^ d ∣ G₀ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [PowerSeries.coeff_map]
    simp only [f0, RingHom.comp_apply]
    rw [hcG, hlow m hm, map_zero]
  obtain ⟨U, hU⟩ := hG₀dvd
  have hUunit : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h1 : PowerSeries.coeff d G₀ = PowerSeries.constantCoeff U := by
      rw [hU, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff]
    rw [← h1, PowerSeries.coeff_map]
    simp only [f0, RingHom.comp_apply]
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C, hcG]
    exact isUnit_iff_ne_zero.mpr hd
  have hmem : ∀ H : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)),
      (∀ m, MvPowerSeries.constantCoeff (PowerSeries.coeff m H) = 0) → Ψ (E.symm H) ∈ T := by
    intro H hH
    have hcoef : ∀ m, ∃ f : Fin n → MvPowerSeries (Fin n) (ResidueField D),
        ∑ j, f j * MvPowerSeries.X j = PowerSeries.coeff m H := fun m => by
      have h1 : PowerSeries.coeff m H ∈
          Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) (ResidueField D))) := by
        rw [← mvPowerSeries_maximalIdeal_eq, ← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
        exact hH m
      obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h1
      exact ⟨f, by simpa [smul_eq_mul] using hf⟩
    choose f hf using hcoef
    have hHdec : H = ∑ j, PowerSeries.C (MvPowerSeries.X j) * PowerSeries.mk (fun m => f m j) := by
      ext m : 1
      rw [map_sum]
      simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      rw [← hf m]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hHdec, map_sum, map_sum]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [map_mul, map_mul, hEsymmC, hΨX]
    simp only [yΨ, Fin.lastCases_castSucc]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hGsplit : G = (G - G₀) + PowerSeries.X ^ d * U := by rw [← hU]; ring
  have h0 : Ψ (E.symm G) = 0 := by
    simp only [G, AlgEquiv.symm_apply_apply]
    exact hΨF
  rw [hGsplit, map_add, map_add, map_mul, map_mul, map_pow, map_pow, hEsymmX, hΨX] at h0
  simp only [yΨ, Fin.lastCases_last] at h0
  have hsub : Ψ (E.symm (G - G₀)) ∈ T := hmem _ fun m => by
    rw [map_sub, PowerSeries.coeff_map, map_sub]
    simp [f0]
  have hxdU : x ^ d * Ψ (E.symm U) ∈ T := by
    rw [eq_neg_of_add_eq_zero_right h0]
    exact T.neg_mem hsub
  obtain ⟨u, hu⟩ := (hUunit.map E.symm).map Ψ
  have hxd : x ^ d = x ^ d * Ψ (E.symm U) * ↑u⁻¹ := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one]
  rw [hxd]
  exact T.mul_mem_right _ hxdU

theorem improvement_isProjection (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    (hx : x ∈ maximalIdeal D) (c : Fin n → ResidueField D) {d : ℕ}
    (hxd : x ^ d ∈ Ideal.span (Set.range fun j : Fin n =>
      φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c j)) * x)) :
    IsProjection D (improvementSubst hD (φ.comp MvPowerSeries.C)
      (fun j => φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c j)) * x)
      (improvement_newVar_mem hφ hx c)) :=
  improvementProjection_isProjection hD hφ (improvement_maximalIdeal_le_radical hφ) hx c hxd _
    (improvementSubst_comp_C hD _ _ _) (improvementSubst_X hD _ _ _)

theorem improvement_finrank_eq_of_charpoly_eq {K K'' : Type*} [Field K] [Field K'']
    {χ : Polynomial K} (hχ : χ.Monic) [Algebra K'' (AdjoinRoot χ)]
    [Module.Finite K'' (AdjoinRoot χ)] (M M' : Type*) [AddCommGroup M] [AddCommGroup M']
    [Module (AdjoinRoot χ) M] [Module (AdjoinRoot χ) M'] [Module K M] [Module K M']
    [IsScalarTower K (AdjoinRoot χ) M] [IsScalarTower K (AdjoinRoot χ) M']
    [Module K'' M] [Module K'' M'] [IsScalarTower K'' (AdjoinRoot χ) M]
    [IsScalarTower K'' (AdjoinRoot χ) M'] [FiniteDimensional K M] [FiniteDimensional K M']
    (h : LinearMap.charpoly ((LinearMap.lsmul (AdjoinRoot χ) M (AdjoinRoot.root χ)).restrictScalars K) =
      LinearMap.charpoly ((LinearMap.lsmul (AdjoinRoot χ) M' (AdjoinRoot.root χ)).restrictScalars K)) :
    Module.finrank K'' M = Module.finrank K'' M' :=
  improvementCharpoly_finrank_eq_of_charpoly_eq hχ M M' h

end LocalInvariant

end LargeCharacteristic

end
