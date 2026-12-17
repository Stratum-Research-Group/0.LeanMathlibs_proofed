import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.Curves.Local.NormalModule.RelativeAlgebraicClosure
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall
import Foliation.Curves.Local.Derivations.ValueGroup
import Foliation.Algebra.Kurschak

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Curves.Local.Derivations Polynomial Slicing

section Alg

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isAlgClosed_relAlgClosure [IsAlgClosed Ω] (K : IntermediateField k Ω) : IsAlgClosed (relAlgClosure K) := by
  apply IsAlgClosed.of_exists_root
  intro p _ hpirr
  have hdeg : (p.map (relAlgClosure K).val.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hpirr).ne'
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root _ hdeg
  have hmem : η ∈ relAlgClosure K := by
    have h0 : p.map (relAlgClosure K).val.toRingHom ≠ 0 :=
      Polynomial.map_ne_zero hpirr.ne_zero
    have := root_mem_relAlgClosure (M := relAlgClosure K) h0 (fun i => by rw [Polynomial.coeff_map]; exact (p.coeff i).2) hη
    rwa [Curves.Local.NormalModule.relAlgClosure_idem] at this
  refine ⟨⟨η, hmem⟩, ?_⟩
  apply Subtype.val_injective
  have h := Polynomial.hom_eval₂ p (RingHom.id _) (relAlgClosure K).val.toRingHom ⟨η, hmem⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_map] at hη
  rw [Polynomial.eval₂_id] at h
  rw [ZeroMemClass.coe_zero, ← hη]
  exact h

theorem mem_relAlgClosure_of_pow_mem (K : IntermediateField k Ω) {c : Ω} {N : ℕ} (hN : 0 < N) (h : c ^ N ∈ relAlgClosure K) :
    c ∈ relAlgClosure K := by
  have h0 : (X ^ N - Polynomial.C (c ^ N) : Polynomial Ω) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hN _
  have hc : ∀ i, (X ^ N - Polynomial.C (c ^ N) : Polynomial Ω).coeff i ∈ relAlgClosure K := by
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    split_ifs <;> simp_all [sub_mem, one_mem, zero_mem]
  have := root_mem_relAlgClosure (M := relAlgClosure K) h0 hc (η := c) (by simp)
  rwa [Curves.Local.NormalModule.relAlgClosure_idem] at this

end Alg

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
  {D : UniformizationData k Ω E} (C : RationalChart D)

theorem epsExtended_of_mem {z : E} (h : z ∈ C.R) : C.epsExtended z = C.toAmbient ⟨z, h⟩ := by
  simp [RationalChart.epsExtended, h]

theorem epsExtended_mul {z w : E} (hz : z ∈ C.R) (hw : w ∈ C.R) : C.epsExtended (z * w) = C.epsExtended z * C.epsExtended w := by
  rw [epsExtended_of_mem C (C.R.mul_mem hz hw), epsExtended_of_mem C hz, epsExtended_of_mem C hw, ← _root_.map_mul]; rfl

theorem epsExtended_add {z w : E} (hz : z ∈ C.R) (hw : w ∈ C.R) : C.epsExtended (z + w) = C.epsExtended z + C.epsExtended w := by
  rw [epsExtended_of_mem C (C.R.add_mem hz hw), epsExtended_of_mem C hz, epsExtended_of_mem C hw, ← _root_.map_add]; rfl

theorem epsExtended_sub {z w : E} (hz : z ∈ C.R) (hw : w ∈ C.R) : C.epsExtended (z - w) = C.epsExtended z - C.epsExtended w := by
  rw [epsExtended_of_mem C (C.R.sub_mem hz hw), epsExtended_of_mem C hz, epsExtended_of_mem C hw, ← _root_.map_sub]; rfl

theorem epsExtended_pow {z : E} (hz : z ∈ C.R) (N : ℕ) : C.epsExtended (z ^ N) = C.epsExtended z ^ N := by
  rw [epsExtended_of_mem C (pow_mem hz N), epsExtended_of_mem C hz, ← _root_.map_pow]; rfl

theorem epsExtended_algebraMap (c : k) : C.epsExtended (algebraMap k E c) = algebraMap k Ω c := by
  rw [epsExtended_of_mem C (C.R.algebraMap_mem c)]
  exact C.toAmbient.commutes c

theorem epsExtended_prod {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i, f i ∈ C.R) :
    C.epsExtended (∏ i ∈ s, f i) = ∏ i ∈ s, C.epsExtended (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← _root_.map_one (algebraMap k E), epsExtended_algebraMap, _root_.map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, epsExtended_mul C (hf a) (Subalgebra.prod_mem _ fun i _ => hf i), ih]

theorem monomial_mem (b : Fin C.r → ℕ) : C.monomial b ∈ C.R :=
  Subalgebra.prod_mem _ fun j _ => pow_mem (C.monomialParam j).2 _

theorem epsExtended_monomial (b : Fin C.r → ℕ) : C.epsExtended (C.monomial b) = ∏ j, C.toAmbient (C.monomialParam j) ^ b j := by
  unfold RationalChart.monomial
  rw [epsExtended_prod C _ _ (fun j => pow_mem (C.monomialParam j).2 _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [epsExtended_pow C (C.monomialParam j).2, epsExtended_of_mem C (C.monomialParam j).2]

variable {C}

theorem epsExtended_monomial_ne_zero (hA : C.MonomialCondition) (b : Fin C.r → ℕ) : C.epsExtended (C.monomial b) ≠ 0 := by
  rw [epsExtended_monomial]
  exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hA.2.2.2.1 j)

theorem xp_ne_zero' (hA : C.MonomialCondition) (j : Fin C.r) : ((C.monomialParam j : C.R) : E) ≠ 0 := by
  intro h
  apply hA.2.2.2.1 j
  have : C.monomialParam j = 0 := Subtype.ext h
  rw [this, _root_.map_zero]

theorem mem_R_and_epsExtended_ne_zero_of_isUnitMulMonomial (hA : C.MonomialCondition) {g : E} (hg : C.IsUnitMulMonomial g) : g ∈ C.R ∧ C.epsExtended g ≠ 0 := by
  obtain ⟨w, hw, b, rfl⟩ := hg
  refine ⟨C.R.mul_mem w.2 (monomial_mem C b), ?_⟩
  rw [epsExtended_mul C w.2 (monomial_mem C b), epsExtended_of_mem C w.2]
  exact mul_ne_zero (hw.map C.toAmbient).ne_zero (epsExtended_monomial_ne_zero hA b)

theorem laurentMonomial_mul_monomial_neg (hA : C.MonomialCondition) (b : Fin C.r → ℤ) :
    C.laurentMonomial b * C.monomial (fun j => (-b j).toNat) = C.monomial (fun j => (b j).toNat) := by
  unfold RationalChart.laurentMonomial RationalChart.monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (xp_ne_zero' hA j)]
  congr 1
  dsimp only
  omega

variable (C)

structure IsRationalChartData : Prop where
  isRational : C.IsOfRationalType
  eq_div_of_mem_chartIntersectBase : ∀ z ∈ chartIntersectBase C, ∃ f g : D.A, (g : E) ≠ 0 ∧ z = (f : E) / g ∧ C.IsUnitMulMonomial (g : E)
  pow_mem_K : ∀ i, D.n i ^ D.rootOrder ∈ D.K
  m_pos : 0 < D.rootOrder
  a_mem_K : ∀ a : D.A, (a : E) ∈ D.K
  isAlgClosed : IsAlgClosed E

variable {C}

theorem epsExtended_coe_eq_rho (h : IsRationalChartData C) (a : D.A) : C.epsExtended (a : E) = D.ρ a := by
  rw [epsExtended_of_mem C (h.isRational.1.A_subset_R a)]; exact h.isRational.1.toAmbient_A a _

theorem rho_mem_KT (a : D.A) : D.ρ a ∈ D.residueField := IntermediateField.subset_adjoin k _ ⟨a, rfl⟩

theorem epsExtended_mem_KT_of_mem_chartIntersectBase (h : IsRationalChartData C) {z : E} (hz : z ∈ chartIntersectBase C) : C.epsExtended z ∈ D.residueField := by
  obtain ⟨f, g, hg0, hzfg, hgU⟩ := h.eq_div_of_mem_chartIntersectBase z hz
  obtain ⟨hgR, hge⟩ := mem_R_and_epsExtended_ne_zero_of_isUnitMulMonomial h.isRational.2.1 hgU
  have hzR : z ∈ C.R := hz.1
  have e : (f : E) = z * g := by rw [hzfg, div_mul_cancel₀ _ hg0]
  have e2 : C.epsExtended (f : E) = C.epsExtended z * C.epsExtended (g : E) := by rw [e, epsExtended_mul C hzR hgR]
  rw [epsExtended_coe_eq_rho h, epsExtended_coe_eq_rho h] at e2
  rw [epsExtended_coe_eq_rho h] at hge
  have : C.epsExtended z = D.ρ f / D.ρ g := by rw [e2, mul_div_cancel_right₀ _ hge]
  rw [this]
  exact div_mem (rho_mem_KT f) (rho_mem_KT g)

theorem epsExtended_mem_relAlgClosure_of_pow_mem_K (h : IsRationalChartData C) {z : E} (hz : z ∈ C.R) {N : ℕ} (hN : 0 < N) (hK : z ^ N ∈ D.K) :
    C.epsExtended z ∈ relAlgClosure D.residueField := by
  apply mem_relAlgClosure_of_pow_mem D.residueField hN
  rw [← epsExtended_pow C hz]
  exact Curves.Local.NormalModule.le_relAlgClosure_self _ (epsExtended_mem_KT_of_mem_chartIntersectBase h ⟨pow_mem hz N, hK⟩)

theorem pow_m_mem_K_of_isHomogeneous (h : IsRationalChartData C) {f : E} (hf : D.IsHomogeneous f) : f ^ D.rootOrder ∈ D.K := by
  obtain ⟨k₀, hk₀, al, rfl⟩ := hf
  rw [mul_pow, ← Finset.prod_pow]
  refine mul_mem (pow_mem hk₀ _) (prod_mem fun i _ => ?_)
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  exact zpow_mem (h.pow_mem_K i) _

theorem epsExtended_xp_mem_relAlgClosure (h : IsRationalChartData C) (i : Fin C.r) : C.epsExtended (C.monomialParam i : E) ∈ relAlgClosure D.residueField := by
  apply epsExtended_mem_relAlgClosure_of_pow_mem_K h (C.monomialParam i).2 h.isRational.2.1.2.1
  rw [h.isRational.2.1.2.2.1 i]
  exact prod_mem fun j _ => zpow_mem (h.isRational.2.1.1 j).1 _

theorem epsExtended_monomial_mem_relAlgClosure (h : IsRationalChartData C) (b : Fin C.r → ℕ) : C.epsExtended (C.monomial b) ∈ relAlgClosure D.residueField := by
  rw [epsExtended_monomial]
  exact prod_mem fun j _ => pow_mem (by rw [← epsExtended_of_mem C (C.monomialParam j).2]; exact epsExtended_xp_mem_relAlgClosure h j) _

theorem epsExtended_n_mem_relAlgClosure (h : IsRationalChartData C) (i : Fin D.numBoundary) : C.epsExtended (D.n i) ∈ relAlgClosure D.residueField :=
  epsExtended_mem_relAlgClosure_of_pow_mem_K h (h.isRational.1.n_mem i) h.m_pos (h.pow_mem_K i)

theorem epsExtended_mem_relAlgClosure_of_mul_monomial_eq (h : IsRationalChartData C) {z w : E} (hz : z ∈ C.R) (hw : w ∈ C.R) (bp bn : Fin C.r → ℕ)
    (e : z * C.monomial bp = w * C.monomial bn) (hwK : C.epsExtended w ∈ relAlgClosure D.residueField) : C.epsExtended z ∈ relAlgClosure D.residueField := by
  have e2 := congrArg C.epsExtended e
  rw [epsExtended_mul C hz (monomial_mem C bp), epsExtended_mul C hw (monomial_mem C bn)] at e2
  have : C.epsExtended z = C.epsExtended w * C.epsExtended (C.monomial bn) / C.epsExtended (C.monomial bp) := by
    rw [← e2, mul_div_cancel_right₀ _ (epsExtended_monomial_ne_zero h.isRational.2.1 bp)]
  rw [this]
  exact div_mem (mul_mem hwK (epsExtended_monomial_mem_relAlgClosure h bn)) (epsExtended_monomial_mem_relAlgClosure h bp)

theorem epsExtended_sg_mem_relAlgClosure (h : IsRationalChartData C) (i : Fin D.numBoundary) : C.epsExtended (C.boundaryParam i : E) ∈ relAlgClosure D.residueField := by
  have hA := h.isRational.2.1
  have e0 := hA.2.2.2.2.2.2.2.2.2 i
  refine epsExtended_mem_relAlgClosure_of_mul_monomial_eq h (C.boundaryParam i).2 (h.isRational.1.n_mem i) (fun j => (C.boundaryExponent i j).toNat)
    (fun j => (-C.boundaryExponent i j).toNat) ?_ (epsExtended_n_mem_relAlgClosure h i)
  rw [e0, mul_assoc, laurentMonomial_mul_monomial_neg hA]

theorem epsExtended_mem_relAlgClosure_of_mem_kappa (h : IsRationalChartData C) {c : E} (hc : c ∈ C.κ) : C.epsExtended c ∈ relAlgClosure D.residueField := by
  have hκR : ∀ c ∈ C.κ, c ∈ C.R := h.isRational.1.isHenselizationAtOrigin.1

  let S : IntermediateField k E :=
    { carrier := {x | x ∈ C.κ ∧ C.epsExtended x ∈ relAlgClosure D.residueField}
      mul_mem' := fun {x y} hx hy => ⟨C.κ.mul_mem hx.1 hy.1, by
        rw [epsExtended_mul C (hκR _ hx.1) (hκR _ hy.1)]; exact mul_mem hx.2 hy.2⟩
      add_mem' := fun {x y} hx hy => ⟨C.κ.add_mem hx.1 hy.1, by
        rw [epsExtended_add C (hκR _ hx.1) (hκR _ hy.1)]; exact add_mem hx.2 hy.2⟩
      algebraMap_mem' := fun c => ⟨C.κ.algebraMap_mem c, by
        rw [epsExtended_algebraMap]; exact IntermediateField.algebraMap_mem _ c⟩
      inv_mem' := fun x hx => by
        refine ⟨C.κ.inv_mem hx.1, ?_⟩
        by_cases hx0 : x = 0
        · rw [hx0, inv_zero, epsExtended_of_mem C C.R.zero_mem]
          have e0 : (⟨0, C.R.zero_mem⟩ : C.R) = 0 := rfl
          rw [e0, _root_.map_zero]; exact zero_mem _
        · have e1 : C.epsExtended x⁻¹ * C.epsExtended x = 1 := by
            rw [← epsExtended_mul C (hκR _ (C.κ.inv_mem hx.1)) (hκR _ hx.1), inv_mul_cancel₀ hx0,
              ← _root_.map_one (algebraMap k E), epsExtended_algebraMap, _root_.map_one]
          have : C.epsExtended x⁻¹ = (C.epsExtended x)⁻¹ := eq_inv_of_mul_eq_one_left e1
          rw [this]; exact inv_mem hx.2 }

  have htt : ∀ j, C.transcendenceBasis j ∈ S := by
    intro j
    refine ⟨h.isRational.1.transcendenceBasis_mem j, ?_⟩
    obtain ⟨f, g, hfg, hf, -, hgA, hg0, -⟩ := h.isRational.2.2.2.1.2.1 j
    apply epsExtended_mem_relAlgClosure_of_pow_mem_K h (hκR _ (h.isRational.1.transcendenceBasis_mem j)) h.m_pos
    rw [hfg, div_pow]
    exact div_mem (pow_m_mem_K_of_isHomogeneous h hf) (pow_mem (h.a_mem_K ⟨g, hgA⟩) _)
  obtain ⟨hle, hfd⟩ := h.isRational.1.κ_fin
  have hF0 : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ S :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact htt j)

  set F0 := IntermediateField.adjoin k (Set.range C.transcendenceBasis)
  have halg : IsAlgebraic F0 c := by
    have h1 : IsAlgebraic F0 (⟨c, hc⟩ : IntermediateField.extendScalars hle) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact (isAlgebraic_algHom_iff (IntermediateField.extendScalars hle).val Subtype.val_injective).mpr h1
  obtain ⟨p, hp0, hpc⟩ := halg
  let ι : F0 →+* C.R :=
    { toFun := fun x => ⟨x, hκR _ (hle x.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : F0 →+* Ω := C.toAmbient.toRingHom.comp ι
  have hcR := hκR c hc
  have hev : C.toAmbient (p.eval₂ ι ⟨c, hcR⟩) = (p.map φ).eval (C.epsExtended c) := by
    rw [Polynomial.eval_map, epsExtended_of_mem C hcR]
    exact Polynomial.hom_eval₂ p ι C.toAmbient.toRingHom ⟨c, hcR⟩
  have hzero : p.eval₂ ι ⟨c, hcR⟩ = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ p ι C.R.val.toRingHom ⟨c, hcR⟩
    rw [ZeroMemClass.coe_zero, ← hpc, Polynomial.aeval_def]
    exact this
  have hq0 : p.map φ ≠ 0 := Polynomial.map_ne_zero hp0
  have hqc : ∀ i, (p.map φ).coeff i ∈ relAlgClosure D.residueField := by
    intro i
    rw [Polynomial.coeff_map]
    have hS := hF0 (p.coeff i).2
    have e : φ (p.coeff i) = C.epsExtended ((p.coeff i : F0) : E) := by
      rw [epsExtended_of_mem C (hκR _ (hle (p.coeff i).2))]; rfl
    rw [e]; exact hS.2
  have hroot : (p.map φ).IsRoot (C.epsExtended c) := by
    rw [Polynomial.IsRoot, ← hev, hzero, _root_.map_zero]
  have := root_mem_relAlgClosure hq0 hqc hroot
  rwa [Curves.Local.NormalModule.relAlgClosure_idem] at this

variable (C)

theorem epsExtended_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i, f i ∈ C.R) :
    C.epsExtended (∑ i ∈ s, f i) = ∑ i ∈ s, C.epsExtended (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, epsExtended_of_mem C C.R.zero_mem]
             exact _root_.map_zero C.toAmbient
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, epsExtended_add C (hf a) (Subalgebra.sum_mem _ fun i _ => hf i), ih]

def prodXp : E := ∏ j, ((C.monomialParam j : C.R) : E)

theorem prodXp_pow (M : ℕ) : prodXp C ^ M = C.monomial (fun _ => M) := by
  unfold prodXp RationalChart.monomial; rw [← Finset.prod_pow]

theorem monomial_add (b c : Fin C.r → ℕ) : C.monomial (b + c) = C.monomial b * C.monomial c := by
  unfold RationalChart.monomial; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by rw [Pi.add_apply, pow_add]

theorem monomial_zero : C.monomial 0 = 1 := by unfold RationalChart.monomial; simp

def localizationAwayXp : Subalgebra k E where
  carrier := {z | ∃ N : ℕ, prodXp C ^ N * z ∈ C.R}
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have : prodXp C ^ (N + M) * (a * b) = (prodXp C ^ N * a) * (prodXp C ^ M * b) := by ring
    rw [this]; exact C.R.mul_mem hN hM
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨N + M, ?_⟩
    have hT : prodXp C ∈ C.R := by rw [← pow_one (prodXp C), prodXp_pow]; exact monomial_mem C _
    have : prodXp C ^ (N + M) * (a + b) = prodXp C ^ M * (prodXp C ^ N * a) + prodXp C ^ N * (prodXp C ^ M * b) := by ring
    rw [this]; exact C.R.add_mem (C.R.mul_mem (pow_mem hT _) hN) (C.R.mul_mem (pow_mem hT _) hM)
  algebraMap_mem' c := ⟨0, by rw [pow_zero, one_mul]; exact C.R.algebraMap_mem c⟩

theorem prodXp_mem : prodXp C ∈ C.R := by rw [← pow_one (prodXp C), prodXp_pow]; exact monomial_mem C _

theorem prodXp_pow_mul_mem_of_le {z : E} {N M : ℕ} (hNM : N ≤ M) (hN : prodXp C ^ N * z ∈ C.R) : prodXp C ^ M * z ∈ C.R := by
  have : prodXp C ^ M * z = prodXp C ^ (M - N) * (prodXp C ^ N * z) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNM]
  rw [this]; exact C.R.mul_mem (pow_mem (prodXp_mem C) _) hN

variable {C}

theorem prodXp_pow_mul_laurentMonomial (hA : C.MonomialCondition) (b : Fin C.r → ℤ) (M : ℕ) (hM : ∀ j, (-b j).toNat ≤ M) :
    prodXp C ^ M * C.laurentMonomial b = C.monomial (fun j => M - (-b j).toNat + (b j).toNat) := by
  rw [prodXp_pow]
  unfold RationalChart.laurentMonomial RationalChart.monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (xp_ne_zero' hA j)]
  congr 1
  have := hM j
  dsimp only
  omega

theorem monomial_pow_mem_K (h : IsRationalChartData C) (b : Fin C.r → ℕ) : C.monomial b ^ C.chartRootOrder ∈ D.K := by
  unfold RationalChart.monomial
  rw [← Finset.prod_pow]
  refine prod_mem fun j _ => ?_
  rw [← pow_mul, mul_comm, pow_mul, h.isRational.2.1.2.2.1 j]
  exact pow_mem (prod_mem fun l _ => zpow_mem (h.isRational.2.1.1 l).1 _) _

theorem epsExtended_prodXp_ne_zero (hA : C.MonomialCondition) : C.epsExtended (prodXp C) ≠ 0 := by
  rw [← pow_one (prodXp C), prodXp_pow]; exact epsExtended_monomial_ne_zero hA _

theorem epsExtended_prodXp_mem_relAlgClosure (h : IsRationalChartData C) : C.epsExtended (prodXp C) ∈ relAlgClosure D.residueField := by
  rw [← pow_one (prodXp C), prodXp_pow]; exact epsExtended_monomial_mem_relAlgClosure h _

theorem epsExtended_prodXp_pow_mul_mem_KT (h : IsRationalChartData C) {z : E} (hzK : z ∈ D.K) {N : ℕ} (hN : prodXp C ^ N * z ∈ C.R) :
    C.epsExtended (prodXp C ^ (C.chartRootOrder * N) * z) ∈ D.residueField := by
  apply epsExtended_mem_KT_of_mem_chartIntersectBase h
  refine ⟨prodXp_pow_mul_mem_of_le C (Nat.le_mul_of_pos_left N h.isRational.2.1.2.1) hN, ?_⟩
  refine mul_mem ?_ hzK
  rw [mul_comm, pow_mul, prodXp_pow]
  exact monomial_pow_mem_K h _

end Chart

end Foliation.AllRanks.Local.Slicing
