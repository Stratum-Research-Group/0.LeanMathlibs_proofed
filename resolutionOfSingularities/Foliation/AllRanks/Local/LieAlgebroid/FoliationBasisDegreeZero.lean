import Foliation.AllRanks.Local.LieAlgebroid.FrameFromEtaleCoordinates

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

section Ext

variable [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ)
include hv

theorem finite_derivation_fieldK : Module.Finite D.K (Derivation k D.K D.K) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k D.K
  have hcard := hs.cardinalMk_eq_trdeg
  rw [hv.trdeg_eq] at hcard
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.1 (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
  let φ : Derivation k D.K D.K →ₗ[D.K] (s → D.K) :=
    { toFun := fun d x => d (x : D.K)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := by
    intro d1 d2 h
    have : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
    exact Algebra.derivationEqOfEqOnTranscendenceBasis k k D.K D.K s _ hs d1 d2 (fun c => by simp) (fun x => congrFun h x)
  exact Module.Finite.of_injective φ hφ

theorem exists_derivation_extension_of_K (d : Derivation k D.K D.K) : ∃ θ : Derivation k E E, ∀ a : D.K, θ (a : E) = ((d a : D.K) : E) := by
  have : Algebra.IsAlgebraic D.K E := hv.isAlgebraic
  obtain ⟨θ, hθ⟩ := CodimOne.PowerSeries.exists_derivation_extend_of_isAlgebraic D.K ((Algebra.linearMap D.K E).compDer d)
  exact ⟨θ, fun a => by simpa using hθ a⟩

theorem derivation_eq_of_eqOn_K {θ1 θ2 : Derivation k E E} (h : ∀ a ∈ D.K, θ1 a = θ2 a) : θ1 = θ2 := by
  have : Algebra.IsAlgebraic D.K E := hv.isAlgebraic
  have : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  obtain ⟨θ, -, hu⟩ := Algebra.derivationExtendsUniquelyAlgebraic k D.K E E (θ1.compAlgebraMap D.K)
  have e1 := hu θ1 rfl
  have e2 := hu θ2 (by ext a; exact (h a a.2).symm)
  rw [e1, e2]

end Ext

section Theta

variable [CharZero k] {n ρ : ℕ} (hv : D.IsValidWithoutGoodOrDensity n ρ)

set_option synthInstance.maxHeartbeats 120000 in
noncomputable def foliationBasis (hv : D.IsValidWithoutGoodOrDensity n ρ) : Module.Basis (Fin ρ) D.K D.F :=
  haveI := finite_derivation_fieldK hv
  haveI : Module.Free D.K D.F := Module.Free.of_divisionRing D.K D.F
  Module.finBasisOfFinrankEq D.K D.F hv.finrank_F

noncomputable def foliationBasisDerivation (hv : D.IsValidWithoutGoodOrDensity n ρ) (j : Fin ρ) : Derivation k E E :=
  (exists_derivation_extension_of_K hv ((foliationBasis hv j : D.F) : Derivation k D.K D.K)).choose

include hv

theorem foliationBasisDerivation_apply_K (j : Fin ρ) (a : D.K) : foliationBasisDerivation hv j (a : E) = (((foliationBasis hv j : D.F) : Derivation k D.K D.K) a : E) :=
  (exists_derivation_extension_of_K hv _).choose_spec a

theorem foliationBasisDerivation_mem_K (j : Fin ρ) : ∀ a ∈ D.K, foliationBasisDerivation hv j a ∈ D.K := fun a ha => by
  have := foliationBasisDerivation_apply_K hv j ⟨a, ha⟩
  simp only at this
  rw [this]; exact SetLike.coe_mem _

theorem foliationBasisDerivation_boundary_div_mem_K (j : Fin ρ) (i : Fin D.numBoundary) :
    foliationBasisDerivation hv j (D.n i) = (foliationBasisDerivation hv j (D.n i) / D.n i) * D.n i ∧ foliationBasisDerivation hv j (D.n i) / D.n i ∈ D.K := by
  have hn0 : D.n i ≠ 0 := TerminalCase.n_ne_zero_of_isValidWithoutGoodOrDensity hv i
  refine ⟨(div_mul_cancel₀ _ hn0).symm, ?_⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hm : 0 < D.rootOrder := hv.isWeakKummerData.1
  have hG : D.n i ^ D.rootOrder ∈ D.K := TerminalCase.n_pow_m_mem_K hv i
  have h1 := foliationBasisDerivation_mem_K hv j _ hG
  rw [Derivation.leibniz_pow] at h1
  simp only [nsmul_eq_mul, smul_eq_mul] at h1
  have hm' : (D.rootOrder : E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e : foliationBasisDerivation hv j (D.n i) / D.n i = ((D.rootOrder : E) * (D.n i ^ (D.rootOrder - 1) * foliationBasisDerivation hv j (D.n i))) /
      ((D.rootOrder : E) * D.n i ^ D.rootOrder) := by
    obtain ⟨m', hm''⟩ : ∃ m', D.rootOrder = m' + 1 := ⟨D.rootOrder - 1, by omega⟩
    rw [hm'', Nat.add_sub_cancel, pow_succ]
    field_simp
  rw [e]
  exact D.K.div_mem h1 (D.K.mul_mem (D.K.natCast_mem _) hG)

theorem foliationBasisDerivation_isHomogeneousDerivation_zero (j : Fin ρ) : IsHomogeneousDerivation D 0 (foliationBasisDerivation hv j) :=
  isHomogeneousDerivation_zero_of_eigen hv (foliationBasisDerivation hv j) (foliationBasisDerivation_mem_K hv j) (fun i => foliationBasisDerivation hv j (D.n i) / D.n i) (fun i => (foliationBasisDerivation_boundary_div_mem_K hv j i).2)
    (fun i => (foliationBasisDerivation_boundary_div_mem_K hv j i).1)

theorem foliationBasisDerivation_mem_extendedFoliation (j : Fin ρ) : foliationBasisDerivation hv j ∈ extendedFoliation D.K D.F :=
  Submodule.subset_span ⟨_, (foliationBasis hv j).2, fun a => foliationBasisDerivation_apply_K hv j a⟩

theorem exists_coeffs_foliationBasisDerivation_of_mem_extendedFoliation {X : Derivation k E E} (hX : X ∈ extendedFoliation D.K D.F) : ∃ c : Fin ρ → E, X = ∑ j, c j • foliationBasisDerivation hv j := by
  have hle : extendedFoliation D.K D.F ≤ Submodule.span E (Set.range (foliationBasisDerivation hv)) := by
    rw [extendedFoliation, Submodule.span_le]
    rintro θ ⟨d, hd, hθ⟩
    have hrepr := (foliationBasis hv).sum_repr ⟨d, hd⟩
    obtain ⟨cf, hd'⟩ : ∃ cf : Fin ρ → D.K, (d : Derivation k D.K D.K) =
        ∑ j, cf j • ((foliationBasis hv j : D.F) : Derivation k D.K D.K) := by
      have := congrArg Subtype.val hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact ⟨_, this.symm⟩
    have hθ' : θ = ∑ j, ((cf j : D.K) : E) • foliationBasisDerivation hv j := by
      refine derivation_eq_of_eqOn_K hv fun a ha => ?_
      rw [hθ ⟨a, ha⟩, Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, hd', Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, IntermediateField.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [IntermediateField.coe_mul, foliationBasisDerivation_apply_K hv j ⟨a, ha⟩]
    rw [hθ']
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (hle hX)
  exact ⟨c, hc.symm⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem foliationBasisDerivation_independent (c : Fin ρ → E) (h : ∑ j, c j • foliationBasisDerivation hv j = 0) : ∀ j, c j = 0 := by
  intro j0
  refine (Module.forall_dual_apply_eq_zero_iff D.K (c j0)).1 fun f => ?_
  have hF : ∑ j, f (c j) • ((foliationBasis hv j : D.F) : Derivation k D.K D.K) = 0 := by
    refine Derivation.ext fun a => ?_
    have h1 := congrArg (fun θ : Derivation k E E => f (θ (a : E))) h
    simp only [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Derivation.zero_apply, map_zero, map_sum] at h1
    have h2 : ∀ j, f (c j * foliationBasisDerivation hv j (a : E)) = ((foliationBasis hv j : D.F) : Derivation k D.K D.K) a * f (c j) := by
      intro j
      rw [foliationBasisDerivation_apply_K hv j a, mul_comm, show (((((foliationBasis hv j : D.F) : Derivation k D.K D.K) a : D.K)) : E) * c j =
        (((foliationBasis hv j : D.F) : Derivation k D.K D.K) a) • c j from by rw [Algebra.smul_def]; rfl, f.map_smul,
        smul_eq_mul]
    rw [Foliation.AllRanks.Local.LieAlgebroid.finset_sum_smul_derivation_apply, Derivation.zero_apply]
    refine (Finset.sum_congr rfl fun j _ => ?_).trans h1
    rw [h2, mul_comm]
  have hF' : ∑ j, f (c j) • foliationBasis hv j = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
    exact hF
  exact (Fintype.linearIndependent_iff.1 (foliationBasis hv).linearIndependent _ hF') j0

end Theta

end Foliation.AllRanks.Local.LieAlgebroid
