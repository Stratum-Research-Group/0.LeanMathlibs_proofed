import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NoetherianOfAdicCompleteQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ChartAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.TaylorLift
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement

noncomputable def monomial {A : Type*} [CommRing A] {n : ℕ} (t : Fin n → A) (α : Fin n → ℕ) : A := ∏ i, t i ^ α i

theorem map_monomial {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ} (t : Fin n → A) (α : Fin n → ℕ) :
    f (monomial t α) = monomial (fun i => f (t i)) α := by
  simp [monomial, map_prod, map_pow]

section
variable {R : Type u} [CommRing R] (x : R)

theorem fg_span_singleton : (Ideal.span {x}).FG := Submodule.fg_span_singleton x

noncomputable abbrev spanMapAdicCompletion : Ideal (AdicCompletion (Ideal.span {x}) R) := (Ideal.span {x}).map (algebraMap R _)

theorem spanMapAdicCompletion_eq : spanMapAdicCompletion x = Ideal.span {algebraMap R (AdicCompletion (Ideal.span {x}) R) x} := by
  simp [spanMapAdicCompletion, Ideal.map_span]

theorem isAdicComplete_spanMapAdicCompletion : IsAdicComplete (spanMapAdicCompletion x) (AdicCompletion (Ideal.span {x}) R) :=
  AdicCompletion.isAdicComplete_self _ (fg_span_singleton x)

theorem mem_span_pow_of_algebraMap_mem_pow (m : ℕ) (r : R) (h : algebraMap R (AdicCompletion (Ideal.span {x}) R) r ∈ spanMapAdicCompletion x ^ m) :
    r ∈ Ideal.span {x} ^ m := by
  have h1 := eval_eq_zero_of_mem_map_pow (Ideal.span {x}) (fg_span_singleton x) _ h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Algebra.algebraMap_self, RingHom.id_apply] at h1
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using h1

theorem exists_sub_algebraMap_mem_pow (m : ℕ) (d : AdicCompletion (Ideal.span {x}) R) :
    ∃ r : R, d - algebraMap R _ r ∈ spanMapAdicCompletion x ^ m := by
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {x}) R m d)
  exact ⟨y, sub_algebraMap_mem_of_eval_eq _ (fg_span_singleton x) d y hy.symm⟩

theorem isSMulRegular_algebraMap_adicCompletion [IsNoetherianRing R] (hx : IsSMulRegular R x) :
    IsSMulRegular (AdicCompletion (Ideal.span {x}) R) (algebraMap R (AdicCompletion (Ideal.span {x}) R) x) :=
  isSMulRegular_algebraMap_of_flat hx

end

section
variable (p : ℕ) [Fact p.Prime]

theorem exists_surjective_adicCompletion_ker_eq_span {S : Type u} [CommRing S] [IsNoetherianRing S] {n : ℕ} (tS : Fin n → S) (hF : IsPBasisPair p tS)
    (α : Fin n → ℕ) (hcS : IsAdicComplete (Ideal.span {(p : S), monomial tS α}) S)
    {R : Type u} [CommRing R] [IsNoetherianRing R] (tR : Fin n → R) (g : R) (hpg : (p : R) = monomial tR α * g)
    (hreg : IsSMulRegular R (monomial tR α))
    (φ1 : S →+* R ⧸ Ideal.span {monomial tR α}) (hsurj : Function.Surjective φ1)
    (hker : ∀ s, φ1 s = 0 → s ∈ Ideal.span {(p : S), monomial tS α})
    (ht : ∀ i, φ1 (tS i) = Ideal.Quotient.mk _ (tR i)) :
    ∃ (ψ : S →+* AdicCompletion (Ideal.span {monomial tR α}) R) (g' : S), Function.Surjective ψ ∧
      (∀ i, ψ (tS i) = algebraMap R _ (tR i)) ∧ ψ g' = algebraMap R _ g ∧
      RingHom.ker ψ = Ideal.span {(p : S) - monomial tS α * g'} := by
  set D := AdicCompletion (Ideal.span {(monomial tR α)}) R
  set cc : Ideal S := Ideal.span {(p : S), monomial tS α} with hccdef
  have hle : Ideal.span {(monomial tR α)} ≤ (spanMapAdicCompletion (monomial tR α)).comap (algebraMap R D) := Ideal.le_comap_map
  set qm : R ⧸ Ideal.span {(monomial tR α)} →+* D ⧸ spanMapAdicCompletion (monomial tR α) :=
    Ideal.quotientMap (spanMapAdicCompletion (monomial tR α)) (algebraMap R D) hle
  have hpdd : (p : D) ∈ spanMapAdicCompletion (monomial tR α) := by
    rw [← map_natCast (algebraMap R D), hpg]
    exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (monomial tR α)))
  have hT : FormalEtaleTarget p (spanMapAdicCompletion (monomial tR α)) (spanMapAdicCompletion (monomial tR α)) := by
    refine ⟨(fg_span_singleton (monomial tR α)).map _, isAdicComplete_spanMapAdicCompletion (monomial tR α), ⟨1, by rw [pow_one]; exact hpdd⟩, le_rfl, ?_⟩
    show ⨅ m : ℕ, (spanMapAdicCompletion (monomial tR α) ⊔ spanMapAdicCompletion (monomial tR α) ^ m) = spanMapAdicCompletion (monomial tR α)
    exact le_antisymm (iInf_le_of_le 1 (by rw [pow_one, sup_idem])) (le_iInf fun _ => le_sup_left)
  obtain ⟨ψ, hψ0, hψt⟩ := formalEtaleLiftExists p S n tS hF D (spanMapAdicCompletion (monomial tR α)) (spanMapAdicCompletion (monomial tR α)) hT (qm.comp φ1)
    (fun i => algebraMap R D (tR i))
    (fun i => by simp only [RingHom.comp_apply, ht, qm, Ideal.quotientMap_mk])
  have hψx : ψ (monomial tS α) = algebraMap R D (monomial tR α) := by
    rw [map_monomial, map_monomial]; simp only [hψt]
  have hqm_surj : Function.Surjective qm := by
    intro d
    obtain ⟨d0, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_pow (monomial tR α) 1 d0
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    simp only [qm, Ideal.quotientMap_mk]
    rw [Ideal.Quotient.eq, ← neg_mem_iff, neg_sub]
    simpa using hr
  have hqm_inj : ∀ r : R ⧸ Ideal.span {(monomial tR α)}, qm r = 0 → r = 0 := by
    intro r hr
    obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp only [qm, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hr
    have := mem_span_pow_of_algebraMap_mem_pow (monomial tR α) 1 r0 (by rw [pow_one]; exact hr)
    rw [pow_one] at this
    exact Ideal.Quotient.eq_zero_iff_mem.2 this
  have hmapcc : cc.map ψ = spanMapAdicCompletion (monomial tR α) := by
    rw [hccdef, Ideal.map_span, Set.image_pair, map_natCast, hψx, spanMapAdicCompletion_eq]
    refine le_antisymm ?_ (Ideal.span_mono (Set.subset_insert _ _))
    rw [Ideal.span_le, Set.insert_subset_iff]
    exact ⟨by rw [← spanMapAdicCompletion_eq]; exact hpdd, Ideal.subset_span⟩
  haveI : IsPrecomplete cc S := hcS.toIsPrecomplete
  haveI : IsHausdorff (cc.map ψ) D := by rw [hmapcc]; exact (isAdicComplete_spanMapAdicCompletion (monomial tR α)).toIsHausdorff
  have hψsurj : Function.Surjective ψ := by
    refine surjective_of_mk_map_comp_surjective (I := cc) ψ ?_
    rw [hmapcc, hψ0]
    exact hqm_surj.comp hsurj
  obtain ⟨g', hg'⟩ := hψsurj (algebraMap R D g)
  set FF : S := (p : S) - monomial tS α * g' with hFF
  have hψFF : ψ FF = 0 := by
    rw [hFF, map_sub, map_mul, map_natCast, hψx, hg', ← map_mul, ← hpg, map_natCast, sub_self]
  have hregD := isSMulRegular_algebraMap_adicCompletion (monomial tR α) hreg
  have hstep : ∀ k : ℕ, ∀ s, ψ s = 0 → s ∈ Ideal.span {FF} ⊔ Ideal.span {monomial tS α} ^ k := by
    intro k
    induction k with
    | zero => intro s _; simp
    | succ k ih =>
      intro s hs
      have h1 : φ1 s = 0 := by
        apply hqm_inj
        have := congrArg (fun f => f s) hψ0
        simp only [RingHom.comp_apply] at this
        rw [← this, hs, map_zero]
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (hker s h1)
      have e : s = a * FF + monomial tS α * (a * g' + b) := by rw [← hab, hFF]; ring
      have h2 : ψ (a * g' + b) = 0 := by
        apply hregD
        simp only [smul_eq_mul, mul_zero]
        rw [← hψx, ← map_mul]
        have := congrArg ψ e
        rw [map_add, map_mul, hψFF, mul_zero, zero_add, hs] at this
        exact this.symm
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (ih _ h2)
      rw [e, ← hyz, mul_add]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mul_mem_left _ _
        (Ideal.mem_span_singleton_self FF))) ?_
      refine Submodule.add_mem _ (Submodule.mem_sup_left (Ideal.mul_mem_left _ _ hy)) (Submodule.mem_sup_right ?_)
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ hz
  refine ⟨ψ, g', hψsurj, hψt, hg', le_antisymm (fun s hs => ?_) ?_⟩
  · rw [RingHom.mem_ker] at hs
    have hQ := isAdicComplete_map_quotient cc hcS (Ideal.span {FF})
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    refine hQ.toIsHausdorff.haus _ fun k => ?_
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hstep k s hs)
    rw [← hyz, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add, ← Ideal.map_pow]
    refine Ideal.mem_map_of_mem _ (Ideal.pow_right_mono ?_ k hz)
    exact Ideal.span_mono (by simp)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hψFF

end
end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
