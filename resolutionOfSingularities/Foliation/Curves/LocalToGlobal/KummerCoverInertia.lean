import Foliation.Curves.LocalToGlobal.KummerCoverRegularParameters

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section Grp
variable {K : IntermediateField k E}

theorem algEquiv_apply_eq_of_mem_base (σ : E ≃ₐ[K] E) {z : E} (hz : z ∈ K) : σ z = z := σ.commutes ⟨z, hz⟩

theorem zpow_apply_eq_of_apply_eq (τ : E ≃ₐ[K] E) {z : E} (h : τ z = z) (j : ℤ) : (τ ^ j) z = z := by
  have hn : ∀ n : ℕ, (τ ^ n) z = z := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · exact_mod_cast hn n
  · rw [zpow_neg, zpow_natCast]
    have := congrArg ((τ ^ n)⁻¹ : E ≃ₐ[K] E) (hn n)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this
    exact this.symm

def stabilizerOfSubalgebra (K : IntermediateField k E) (St : Subalgebra k E) : Subgroup (E ≃ₐ[K] E) where
  carrier := {σ | ∀ s, s ∈ St ↔ σ s ∈ St}
  mul_mem' := by
    intro a b ha hb s
    rw [AlgEquiv.mul_apply]
    exact (hb s).trans (ha (b s))
  one_mem' := fun s => Iff.rfl
  inv_mem' := by
    intro a ha s
    have h := ha (a⁻¹ s)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h
    exact h.symm

def restrictToSubalgebraHom (K : IntermediateField k E) (St : Subalgebra k E) : stabilizerOfSubalgebra K St →* RingAut St where
  toFun σ :=
    { toFun := fun s => ⟨σ.1 s, (σ.2 s).1 s.2⟩
      invFun := fun s => ⟨σ.1⁻¹ s, ((stabilizerOfSubalgebra K St).inv_mem σ.2 s).1 s.2⟩
      left_inv := fun s => Subtype.ext (by
        show σ.1⁻¹ (σ.1 s) = s
        rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
      right_inv := fun s => Subtype.ext (by
        show σ.1 (σ.1⁻¹ s) = s
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
      map_mul' := fun a b => Subtype.ext (map_mul σ.1 _ _)
      map_add' := fun a b => Subtype.ext (map_add σ.1 _ _) }
  map_one' := RingEquiv.ext fun s => Subtype.ext rfl
  map_mul' := fun a b => RingEquiv.ext fun s => Subtype.ext rfl

theorem restrictToSubalgebraHom_apply (St : Subalgebra k E) (σ : stabilizerOfSubalgebra K St) (s : St) :
    ((restrictToSubalgebraHom K St σ s : St) : E) = σ.1 s := rfl

end Grp

section

variable {S : StrictHenselianSetting k Ω E}

theorem x_fixed_of_chartMonomialCoord_fixed (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (τ : E ≃ₐ[S.functionField] E)
    (hx : ∀ i, τ (S.chartMonomialCoord c i) = S.chartMonomialCoord c i) {γ : ℝ} (hγ : γ ∈ c.lattice) : τ (S.liftedMonomial γ) = S.liftedMonomial γ := by
  obtain ⟨b, hb⟩ := exists_X_eq_prod_chartMonomialCoord_zpow h1 hS c hc hγ
  rw [hb, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, hx i]

theorem omega_fixed_of_fixed (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ c.lattice) (hMQ : ∀ i, M i ∈ divisibleValueGroup S.residueField) (τ : E ≃ₐ[S.functionField] E)
    (hx : ∀ i, τ (S.chartMonomialCoord c i) = S.chartMonomialCoord c i) (hω : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → τ (S.scaledParam M i) = S.scaledParam M i)
    (l : Fin S.dim) : τ (S.scaledParam M l) = S.scaledParam M l := by
  have hn : ∀ i, S.regularParams i = S.scaledParam M i * S.liftedMonomial (M i) := fun i => by
    unfold scaledParam; rw [div_mul_cancel₀ _ (LiftAlgebra.X_ne_zero h1 hS (hMQ i))]
  have hnfix : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → τ (S.regularParams i) = S.regularParams i := fun i hi => by
    rw [hn i, map_mul, hω i hi, x_fixed_of_chartMonomialCoord_fixed h1 hS hc τ hx (hM i)]
  have hnl : τ (S.regularParams l) = S.regularParams l := by
    obtain ⟨c0, hc0, a, ha, e⟩ := hS.regularParams_homogeneous l
    rw [e, map_mul, algEquiv_apply_eq_of_mem_base τ hc0, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀]
    by_cases hi : (i : ℕ) < S.numRoots
    · rw [hnfix i hi]
    · rw [ha i (not_lt.1 hi), zpow_zero, zpow_zero]
  unfold scaledParam
  rw [map_div₀, hnl, x_fixed_of_chartMonomialCoord_fixed h1 hS hc τ hx (hM l)]

theorem apply_up_towerCoord_eq_add (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) (τ : E ≃ₐ[S.functionField] E)
    (hx : ∀ i, τ (S.chartMonomialCoord c i) = S.chartMonomialCoord c i) (p : S.extendedTower.Index) :
    τ (S.residueEvalInv (c.normalizedCoord p)) = S.residueEvalInv (c.normalizedCoord p) + S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - τ (S.residueEvalInv (c.center p))) := by
  have hρQ := lat_subset_divisibleValueGroup hc _ (hc.radius_mem_lattice p)
  have hX0 := LiftAlgebra.X_ne_zero h1 hS hρQ
  rw [up_towerCoord_eq hS h1 hc p, map_mul, map_sub, map_inv₀, x_fixed_of_chartMonomialCoord_fixed h1 hS hc τ hx (hc.radius_mem_lattice p),
    algEquiv_apply_eq_of_mem_base τ (up_towerElement_mem_baseField hS h1 p), LiftAlgebra.X_neg h1 hS hρQ]
  ring

theorem inertiaSet_fixes_kummerExtension (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) (hMQ : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    [hreg : IsRegularLocalRing (S.chartInterKummer c M)]
    (hspan : Ideal.span {a : S.chartInterKummer c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
      ∃ i, (a : E) = S.scaledParam M i} = maximalIdeal (S.chartInterKummer c M))
    (hdim : ringKrullDim (S.chartInterKummer c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞))
    (hc0 : ∀ (τ : E ≃ₐ[S.functionField] E) (p : S.extendedTower.Index), S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - τ (S.residueEvalInv (c.center p))) = 0 ∨
        IsUnitMulLaurentMonomial (S.chartInterKummer c M) (S.chartMonomialCoord c) (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - τ (S.residueEvalInv (c.center p)))))
    (hfrac : ∀ x ∈ S.kummerExtension c, ∃ a ∈ S.chartInterKummer c M, ∃ b ∈ S.chartInterKummer c M, b ≠ 0 ∧ x = a / b)
    (σ : E ≃ₐ[S.functionField] E) (hσS : ∀ s, s ∈ S.chartInterKummer c M ↔ σ s ∈ S.chartInterKummer c M)
    (hres : ∀ s ∈ S.chartInterKummer c M, σ s - s = 0 ∨ (σ s - s)⁻¹ ∉ S.chartInterKummer c M)
    (hx : ∀ i, σ (S.chartMonomialCoord c i) = S.chartMonomialCoord c i)
    (hω : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → σ (S.scaledParam M i) = S.scaledParam M i) :
    ∀ h ∈ S.kummerExtension c, σ h = h := by
  classical
  haveI := ktil_finiteDimensional hS h1 hc
  haveI := ktil_normal hS h1 hc
  haveI : CharZero k := hS.charZero
  letI : Algebra ℚ (S.chartInterKummer c M) := ((algebraMap k (S.chartInterKummer c M)).comp (algebraMap ℚ k)).toAlgebra

  have hωall : ∀ l, σ (S.scaledParam M l) = S.scaledParam M l := omega_fixed_of_fixed h1 hS hc hM hMQ σ hx hω
  have hσH : σ ∈ stabilizerOfSubalgebra S.functionField (S.chartInterKummer c M) := hσS

  let σK := AlgEquiv.restrictNormalHom (S.kummerExtension c) σ
  have hfo : IsOfFinOrder σK := isOfFinOrder_of_finite σK
  have hn : 0 < orderOf σK := hfo.orderOf_pos
  have hσn : ∀ s ∈ S.chartInterKummer c M, (σ ^ orderOf σK) s = s := fun s hs => by
    have hK : s ∈ S.kummerExtension c := hs.2
    have := AlgEquiv.restrictNormalHom_apply (S.kummerExtension c) (σ ^ orderOf σK) ⟨s, hK⟩
    rw [map_pow, pow_orderOf_eq_one, AlgEquiv.one_apply] at this
    exact this.symm
  let ρ := restrictToSubalgebraHom S.functionField (S.chartInterKummer c M)
  let τ : RingAut (S.chartInterKummer c M) := ρ ⟨σ, hσH⟩
  have hτfin : IsOfFinOrder τ := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨orderOf σK, hn, RingEquiv.ext fun s => Subtype.ext ?_⟩
    rw [← map_pow]
    show (σ ^ orderOf σK) s = s
    exact hσn s s.2
  let Γ := Subgroup.zpowers τ
  haveI : Finite Γ := hτfin.finite_zpowers
  have hpick : ∀ g : Γ, ∃ j : ℤ, (g : RingAut (S.chartInterKummer c M)) = ρ (⟨σ, hσH⟩ ^ j) := fun g => by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 g.2
    exact ⟨j, by rw [← hj, map_zpow]⟩
  choose jj hjj using hpick
  have happ : ∀ (g : Γ) (s : S.chartInterKummer c M), (((g : RingAut (S.chartInterKummer c M)) s : S.chartInterKummer c M) : E) = (σ ^ jj g) s := by
    intro g s; rw [hjj g]; rfl
  have hpowH : ∀ j : ℤ, ∀ s, s ∈ S.chartInterKummer c M ↔ (σ ^ j) s ∈ S.chartInterKummer c M := fun j => zpow_mem hσH j
  have hxj : ∀ (j : ℤ) i, (σ ^ j) (S.chartMonomialCoord c i) = S.chartMonomialCoord c i := fun j i => zpow_apply_eq_of_apply_eq σ (hx i) j
  have hωj : ∀ (j : ℤ) l, (σ ^ j) (S.scaledParam M l) = S.scaledParam M l := fun j l => zpow_apply_eq_of_apply_eq σ (hωall l) j

  let eqv := Fintype.equivFin (S.extendedTower.Index ⊕ Fin S.dim)
  let y := stilRegularParams hS h1 h7 hc hM
  let x' : Fin S.frame.valueRank → S.chartInterKummer c M := fun i => y (Sum.inl i)
  let u' : Fin (Fintype.card (S.extendedTower.Index ⊕ Fin S.dim)) → S.chartInterKummer c M := fun q => y (Sum.inr (eqv.symm q))
  let cc : Γ → Fin (Fintype.card (S.extendedTower.Index ⊕ Fin S.dim)) → S.chartInterKummer c M := fun g q =>
    ((g : RingAut (S.chartInterKummer c M)) (u' q)) - u' q
  have hm : maximalIdeal (S.chartInterKummer c M) = Ideal.span (Set.range x' ∪ Set.range u') := by
    rw [← hspan, stilRegularParams_range_eq hS h1 h7 hc hM]
    congr 1
    ext z; constructor
    · rintro ⟨(i | q), rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨eqv q, by simp [u', y]⟩
    · rintro (⟨i, rfl⟩ | ⟨q, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr (eqv.symm q), rfl⟩
  obtain ⟨hprime, hndvd⟩ := chartMonomialCoord_prime_and_not_dvd_in_Stil hS h1 h7 hc hM hspan hdim
  have key := Local.Uniformization.inertiaSet_act_eq_one_of_zeta_eq_one x' u' Γ.subtype (fun _ _ => 1) (fun _ _ => 0) cc hm hprime hndvd
    (fun g i => Subtype.ext (by
      rw [Subgroup.coe_subtype, happ g]
      simp [x', y, stilRegularParams, hxj]))
    (fun g q => by
      simp [cc])
    (fun g q => by
      rcases h : eqv.symm q with p | l
      · have hu := apply_up_towerCoord_eq_add hS h1 hc (σ ^ jj g) (hxj (jj g)) p
        rcases hc0 (σ ^ jj g) p with h0 | ⟨v, hv, hv0, hvi, b, hb⟩
        · left
          apply Subtype.ext
          show (((g : RingAut (S.chartInterKummer c M)) (u' q) : S.chartInterKummer c M) : E) - (u' q : E) = 0
          rw [happ g]
          simp only [u', y, stilRegularParams, h, Sum.elim_inr, Sum.elim_inl]
          rw [hu, h0]; ring
        · right
          refine ⟨⟨⟨v, hv⟩, ⟨v⁻¹, hvi⟩, Subtype.ext (mul_inv_cancel₀ hv0), Subtype.ext (inv_mul_cancel₀ hv0)⟩,
            fun i => (b i).toNat, fun i => (-b i).toNat, ?_⟩
          apply Subtype.ext
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd, Units.val_mk]
          show ((((g : RingAut (S.chartInterKummer c M)) (u' q) : S.chartInterKummer c M) : E) - (u' q : E)) * _ = _
          rw [happ g]
          simp only [u', y, stilRegularParams, h, Sum.elim_inr, Sum.elim_inl, x']
          rw [hu, add_sub_cancel_left, hb, mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          have hx0 : S.chartMonomialCoord c i ≠ 0 := LiftAlgebra.X_ne_zero h1 hS (hc.isBaseChart.exponent_mem i)
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hx0]
          congr 1
          omega
      · left
        apply Subtype.ext
        show (((g : RingAut (S.chartInterKummer c M)) (u' q) : S.chartInterKummer c M) : E) - (u' q : E) = 0
        rw [happ g]
        simp only [u', y, stilRegularParams, h, Sum.elim_inr]
        rw [hωj]; ring)
    (σ := ⟨τ, Subgroup.mem_zpowers τ⟩)
    (fun s hs => by
      obtain ⟨w, hw⟩ := hs
      have e1 : (τ s : E) - s = (w : S.chartInterKummer c M) := by rw [hw]; rfl
      have hw1 : ((w : S.chartInterKummer c M) : E) * ((w⁻¹ : (S.chartInterKummer c M)ˣ) : S.chartInterKummer c M) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      have hτs : (τ s : E) = σ s := rfl
      rcases hres s s.2 with h0 | hni
      · rw [← hτs, e1] at h0; rw [h0, zero_mul] at hw1; exact zero_ne_one hw1
      · apply hni
        have hinv : ((w : S.chartInterKummer c M) : E)⁻¹ = ((w⁻¹ : (S.chartInterKummer c M)ˣ) : S.chartInterKummer c M) :=
          (eq_inv_of_mul_eq_one_right hw1).symm
        rw [← hτs, e1, hinv]; exact Subtype.mem _)
    (fun _ => rfl)

  have hfixS : ∀ s ∈ S.chartInterKummer c M, σ s = s := by
    intro s hs
    have := congrArg (fun f : RingAut (S.chartInterKummer c M) => ((f ⟨s, hs⟩ : S.chartInterKummer c M) : E)) key
    exact this
  intro h hh
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac h hh
  rw [map_div₀, hfixS a ha, hfixS b hb]

end

end Foliation.Curves.LocalToGlobal
