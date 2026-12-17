import Foliation.AllRanks.Local.IndEtale.NagataTraceDual

universe u

namespace Foliation.AllRanks.Local.IndEtale

open Polynomial IsLocalRing

variable {A R Ω K L : Type u} [CommRing A] [IsDomain A] [CommRing R] [IsDomain R] [Field Ω] [Field K] [Field L]
  [Algebra A R] [Algebra R Ω] [Algebra A Ω] [IsScalarTower A R Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω]
  [IsScalarTower A K Ω] [Algebra K L] [Algebra A L] [IsScalarTower A K L] (ι : L →ₐ[K] Ω)

variable (A K L) in

def traceDualOfNormalisation : Submodule A L where
  carrier := {y | ∀ b : L, IsIntegral A b → ∃ a : A, algebraMap A K a = Algebra.trace K L (y * b)}
  add_mem' := fun {x y} hx hy b hb => by
    obtain ⟨a, ha⟩ := hx b hb
    obtain ⟨c, hc⟩ := hy b hb
    exact ⟨a + c, by rw [_root_.map_add, ha, hc, add_mul, _root_.map_add]⟩
  zero_mem' := fun b _ => ⟨0, by simp⟩
  smul_mem' := fun c x hx b hb => by
    obtain ⟨a, ha⟩ := hx b hb
    refine ⟨c * a, ?_⟩
    rw [_root_.map_mul, ha, smul_mul_assoc, ← IsScalarTower.algebraMap_smul K c, _root_.map_smul, smul_eq_mul]

theorem traceDualOfNormalisation_mul_mem {y b : L} (hy : y ∈ traceDualOfNormalisation A K L) (hb : IsIntegral A b) : y * b ∈ traceDualOfNormalisation A K L := fun c hc => by
  rw [mul_assoc]; exact hy _ (hb.mul hc)

theorem mem_traceDualOfNormalisation_of_isIntegral [IsIntegrallyClosed A] [FiniteDimensional K L] {y : L} (hy : IsIntegral A y) :
    y ∈ traceDualOfNormalisation A K L := fun _ hb =>
  IsIntegrallyClosed.algebraMap_eq_of_integral (Algebra.isIntegral_trace (hy.mul hb))

set_option maxHeartbeats 800000 in

theorem embeddingIdempotent_trace_expansion [IsNoetherianRing A] [IsIntegrallyClosed A] [Module.Flat A R] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [IsAlgClosed Ω] [DecidableEq (L →ₐ[K] Ω)] (hinj : Function.Injective (algebraMap R Ω))
    (hd : ∀ y ∈ traceDualOfNormalisation A K L, ∃ r : R, algebraMap R Ω r = ι y) {g : L} {g0 : R} (hg : algebraMap R Ω g0 = ι g) :
    ∃ (m : ℕ) (a : Fin m → R) (s : Fin m → L), (∀ i, IsIntegral A (s i) ∧ IsIntegral A (s i * g)) ∧
      ∀ τ : L →ₐ[K] Ω, ∑ i, algebraMap R Ω (a i) * τ (s i) = if τ = ι then 1 else 0 := by
  classical
  obtain ⟨t, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  let bd := (Algebra.traceForm K L).dualBasis (traceForm_nondegenerate K L) b
  have hbd : ∀ i j, Algebra.trace K L (bd i * b j) = if j = i then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_left (traceForm_nondegenerate K L) b i j
  have hfg : (traceDualOfNormalisation A K L).FG := by
    refine Submodule.FG.of_le (Submodule.fg_span (Set.finite_range bd)) fun y hy => ?_
    rw [← bd.sum_repr y]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha⟩ := hy (b i) (hb i)
    have e : bd.repr y i = algebraMap A K a := by
      rw [ha]; exact LinearMap.BilinForm.dualBasis_repr_apply (traceForm_nondegenerate K L) b y i
    rw [e, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let N : Submodule A L := traceDualOfNormalisation A K L ⊔ (traceDualOfNormalisation A K L).map (LinearMap.mulLeft A g)
  have hN : ∀ y ∈ N, ∃ r : R, algebraMap R Ω r = ι y := by
    intro y hy
    obtain ⟨y1, h1, _, ⟨y2, h2, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨r1, e1⟩ := hd y1 h1
    obtain ⟨r2, e2⟩ := hd y2 h2
    exact ⟨r1 + g0 * r2, by rw [_root_.map_add, _root_.map_mul, e1, e2, hg, _root_.map_add, LinearMap.mulLeft_apply, _root_.map_mul]⟩
  haveI : Module.Finite A N := Module.Finite.iff_fg.2 (hfg.sup (hfg.map _))
  haveI : Module.FinitePresentation A N := Module.finitePresentation_of_finite A N
  choose ρ hρ using fun y : N => hN y y.2
  let h₁ : N →ₗ[A] R :=
    { toFun := ρ
      map_add' := fun x y => hinj (by rw [_root_.map_add, hρ, hρ, hρ, Submodule.coe_add, _root_.map_add])
      map_smul' := fun c x => hinj (by
        rw [hρ, RingHom.id_apply, Algebra.smul_def c (ρ x), _root_.map_mul, hρ, ← embedding_algebraMap_comm (R := R) ι, ← _root_.map_mul,
          Submodule.coe_smul, Algebra.smul_def]) }
  obtain ⟨m, h₂, h₃, hfac⟩ := Module.Flat.exists_factorization_of_finitePresentation h₁
  have hbN : ∀ j, b j ∈ N := fun j => Submodule.mem_sup_left (mem_traceDualOfNormalisation_of_isIntegral (hb j))
  let s : Fin m → L := fun i => ∑ j, algebraMap A K (h₂ ⟨b j, hbN j⟩ i) • bd j
  have hsb : ∀ i j, Algebra.trace K L (s i * b j) = algebraMap A K (h₂ ⟨b j, hbN j⟩ i) := by
    intro i j
    simp only [s, Finset.sum_mul, smul_mul_assoc, _root_.map_sum, _root_.map_smul, hbd, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  have hs : ∀ i (y : N), algebraMap A K (h₂ y i) = Algebra.trace K L (s i * y) := by
    intro i y
    obtain ⟨⟨d, hd0⟩, hdc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (b.repr (y : L))
    choose c hc using hdc
    have hdK : algebraMap A K d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd0
    have e1 : d • y = ∑ j, c j • (⟨b j, hbN j⟩ : N) := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_sum]
      conv_lhs => rw [← b.sum_repr (y : L), Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, ← IsScalarTower.algebraMap_smul K (c j), hc j, ← smul_assoc]
    have e2 : algebraMap A K d • (y : L) = ∑ j, algebraMap A K (c j) • b j := by
      have := congrArg Subtype.val e1
      rw [Submodule.coe_smul, Submodule.coe_sum] at this
      simpa only [IsScalarTower.algebraMap_smul, Submodule.coe_smul] using this
    apply mul_left_cancel₀ hdK
    have e3 : d * h₂ y i = ∑ j, c j * h₂ ⟨b j, hbN j⟩ i := by
      have := congrArg (fun z => h₂ z i) e1
      simpa only [_root_.map_smul, _root_.map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul] using this
    rw [← _root_.map_mul, e3, ← smul_eq_mul, ← _root_.map_smul, ← mul_smul_comm, e2, Finset.mul_sum, _root_.map_sum, _root_.map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, _root_.map_smul, hsb, _root_.map_mul, smul_eq_mul]
  have hne : traceDualOfNormalisation A K L ≠ ⊥ := fun h => one_ne_zero ((Submodule.eq_bot_iff _).1 h 1 (mem_traceDualOfNormalisation_of_isIntegral isIntegral_one))
  refine ⟨m, fun i => h₃ (Finsupp.single i 1), s, fun i => ⟨?_, ?_⟩, ?_⟩
  · refine isIntegral_of_smul_mem_submodule (traceDualOfNormalisation A K L) hne hfg _ fun y hy c hc => ?_
    exact ⟨_, (hs i ⟨y * c, Submodule.mem_sup_left (traceDualOfNormalisation_mul_mem hy hc)⟩).trans (by rw [smul_eq_mul, mul_assoc])⟩
  · refine isIntegral_of_smul_mem_submodule (traceDualOfNormalisation A K L) hne hfg _ fun y hy c hc => ?_
    exact ⟨_, (hs i ⟨g * (y * c), Submodule.mem_sup_right ⟨y * c, traceDualOfNormalisation_mul_mem hy hc, rfl⟩⟩).trans
      (by rw [smul_eq_mul]; congr 1; ring)⟩
  · have hli := linearIndependent_algHom_toLinearMap K L Ω
    rw [Fintype.linearIndependent_iff] at hli
    have key := hli (fun τ => ∑ i, algebraMap R Ω (h₃ (Finsupp.single i 1)) * τ (s i) - if τ = ι then 1 else 0) (by
      refine b.ext fun j => ?_
      have e1 : ι (b j) = ∑ i, algebraMap R Ω (h₃ (Finsupp.single i 1)) * ∑ τ : L →ₐ[K] Ω, τ (s i * b j) := by
        have h1 : ρ ⟨b j, hbN j⟩ = h₃ (h₂ ⟨b j, hbN j⟩) := LinearMap.congr_fun hfac _
        rw [← hρ ⟨b j, hbN j⟩, h1]
        conv_lhs => rw [← Finsupp.univ_sum_single (h₂ ⟨b j, hbN j⟩), _root_.map_sum, _root_.map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← trace_eq_sum_embeddings, hsb, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A R Ω,
          ← _root_.map_mul, mul_comm, ← Algebra.smul_def, ← _root_.map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        LinearMap.zero_apply, Finset.sum_mul]
      rw [e1, Finset.sum_comm, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => by rw [_root_.map_mul, mul_assoc])
    exact fun τ => sub_eq_zero.1 (key τ)

end Foliation.AllRanks.Local.IndEtale
