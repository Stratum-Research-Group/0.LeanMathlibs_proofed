import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstLinearPart
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect

section
variable {j p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] [PerfectRing P p]

noncomputable def inequality (I : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

omit [CharP P p] [PerfectRing P p] in
lemma prod_X_pow_eq (e : Fin j → ℕ) :
    (∏ m, X m ^ e m : series j P) = MvPowerSeries.monomial (Finsupp.equivFunOnFinite.symm e) (1 : P) := by
  classical
  have key : ∀ s : Finset (Fin j),
      (MvPowerSeries.monomial (∑ m ∈ s, Finsupp.single m (e m)) (1 : P) : series j P) = ∏ m ∈ s, X m ^ e m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, X_pow_eq, monomial_mul_monomial, one_mul]
  rw [Finsupp.equivFunOnFinite_symm_eq_sum, key]

lemma norm_frobenius_symm_le (x : P) {C : ℝ} (h : ‖x‖ ≤ C) :
    ‖(frobeniusEquiv P p).symm x‖ ≤ max 1 C := by
  set y := (frobeniusEquiv P p).symm x with hydef
  have hy : y ^ p = x := frobeniusEquiv_symm_pow_p (R := P) (p := p) (x := x)
  by_cases h1 : ‖y‖ ≤ 1
  · exact le_max_of_le_left h1
  · push_neg at h1
    refine le_max_of_le_right (le_trans ?_ h)
    rw [← hy, norm_pow]
    calc ‖y‖ = ‖y‖ ^ 1 := (pow_one _).symm
      _ ≤ ‖y‖ ^ p := pow_le_pow_right₀ h1.le hp.out.one_lt.le

theorem decomposition_eq (f : series j P) (hf : IsBounded f) : ∃ g : (Fin j → Fin p) → series j P,
    (∀ I, IsBounded (g I)) ∧ f = ∑ I, (∏ m, X m ^ (I m : ℕ)) * g I ^ p := by
  classical
  have : ExpChar P p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨C, hC⟩ := hf
  let h : (Fin j → Fin p) → series j P := fun I K => coeff (p • K + inequality I) f
  let g : (Fin j → Fin p) → series j P := fun I => map (frobeniusEquiv P p).symm.toRingHom (h I)
  have hg : ∀ I, g I ^ p = expand p hp0 (h I) := by
    intro I
    rw [← map_frobenius_expand (p := p) (hp := hp0), map_expand, map_map]
    congr 1
    ext K
    simp [g, coeff_map]
  refine ⟨g, fun I => ⟨max 1 C, fun K => norm_frobenius_symm_le _ (hC _)⟩, ?_⟩
  ext M
  rw [map_sum]
  simp_rw [prod_X_pow_eq, coeff_monomial_mul, one_mul, hg]
  let I₀ : Fin j → Fin p := fun m => ⟨M m % p, Nat.mod_lt _ hp.out.pos⟩
  rw [Finset.sum_eq_single I₀]
  · have hle : Finsupp.equivFunOnFinite.symm (fun m => ((I₀ m : Fin p) : ℕ)) ≤ M := fun m => by
      simp [I₀]; exact Nat.mod_le _ _
    rw [if_pos hle]
    let K₀ : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => M m / p
    have hK : M - Finsupp.equivFunOnFinite.symm (fun m => ((I₀ m : Fin p) : ℕ)) = p • K₀ := by
      ext m; simp [K₀, I₀]; have := Nat.div_add_mod (M m) p; omega
    rw [hK, coeff_expand_smul]
    show coeff M f = coeff (p • K₀ + inequality I₀) f
    have hM : p • K₀ + inequality I₀ = M := by
      ext m; simp [K₀, I₀, inequality]; have := Nat.div_add_mod (M m) p; omega
    rw [hM]
  · intro I _ hI
    split_ifs with hle
    · obtain ⟨m, hm⟩ := Function.ne_iff.1 hI
      have hnd : ¬ p ∣ (M - Finsupp.equivFunOnFinite.symm (fun m => ((I m : Fin p) : ℕ))) m := by
        rintro ⟨c, hc⟩
        apply hm; apply Fin.ext
        have h1 : (I m : ℕ) ≤ M m := by simpa using hle m
        have h2 : (M - Finsupp.equivFunOnFinite.symm (fun m => ((I m : Fin p) : ℕ))) m = M m - I m := by
          simp
        rw [h2] at hc
        have h3 : M m = (I m : ℕ) + p * c := by omega
        show (I m : ℕ) = M m % p
        rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (I m).2]
      exact coeff_expand_of_not_dvd p hp0 _ hnd
    · rfl
  · simp

end

section
variable {p j : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] (G : GlobalFrame p j P)

lemma charP_base : CharP G.E p :=
  charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p

lemma support_subset_degree_one {σ : Type} {R : Type u} [NormedField R] {g : MvPowerSeries σ R}
    (h : constantCoeff g = 0) : support 1 g := fun J hJ => by
  have : J = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hJ
  subst this; simpa using h

lemma coeff_single_C {R : Type u} [CommRing R] (b : Fin j) (c : R) :
    coeff (Finsupp.single b 1) (C c : MvPowerSeries (Fin j) R) = 0 := by
  rw [coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]

lemma degree_single (b : Fin j) : (Finsupp.single b 1 : Fin j →₀ ℕ).degree = 1 := by
  simp [Finsupp.degree_single]

lemma taylorRemainder_const (x : G.E) : constantCoeff (G.taylor x - C x) = 0 := by
  rw [map_sub, G.taylor_coeff, constantCoeff_C, sub_self]

lemma derivation_mul (b : Fin j) (x y : G.E) :
    coeff (Finsupp.single b 1) (G.taylor (x * y)) =
      x * coeff (Finsupp.single b 1) (G.taylor y) + y * coeff (Finsupp.single b 1) (G.taylor x) := by
  set rx := G.taylor x - C x with hrx
  set ry := G.taylor y - C y with hry
  have e : G.taylor (x * y) = C (x * y) + C x * ry + C y * rx + rx * ry := by
    rw [map_mul, map_mul C, hrx, hry]; ring
  have h2 : coeff (Finsupp.single b 1) (rx * ry) = 0 :=
    ((support_subset_degree_one (taylorRemainder_const G x)).mul (support_subset_degree_one (taylorRemainder_const G y))) _ (by rw [degree_single]; norm_num)
  rw [e, map_add, map_add, map_add, h2, coeff_single_C, coeff_C_mul, coeff_C_mul, hrx, hry,
    map_sub, map_sub, coeff_single_C, coeff_single_C]
  ring

lemma derivation_pow_char (b : Fin j) (x : G.E) : coeff (Finsupp.single b 1) (G.taylor (x ^ p)) = 0 := by
  have := charP_base G
  have : CharP (series j G.E) p := charP_of_injective_algebraMap (algebraMap G.E (series j G.E)).injective p
  set r := G.taylor x - C x with hr
  have e : G.taylor x = C x + r := by rw [hr]; ring
  rw [map_pow, e, add_pow_char, ← map_pow, map_add, coeff_single_C]
  have := (support_subset_degree_one (taylorRemainder_const G x)).pow p
  rw [zero_add]
  exact this _ (by rw [degree_single, one_mul]; exact hp.out.one_lt)

noncomputable def pairingOrder (b : Fin j) (f : G.O) : G.O :=
  ⟨pairing b (f : series j P), (G.O_eq _).2 (isBounded_pderiv ((G.O_eq _).1 f.2) b)⟩

lemma coe_pairingOrder (b : Fin j) (f : G.O) : (pairingOrder G b f : series j P) = pairing b (f : series j P) := rfl

lemma integralPderiv_add (b : Fin j) (f g : G.O) : pairingOrder G b (f + g) = pairingOrder G b f + pairingOrder G b g :=
  Subtype.ext (by simp only [coe_pairingOrder, Subalgebra.coe_add, pderiv_add])

lemma integralPderiv_mul (b : Fin j) (f g : G.O) : pairingOrder G b (f * g) = f * pairingOrder G b g + g * pairingOrder G b f :=
  Subtype.ext (by
    simp only [coe_pairingOrder, Subalgebra.coe_mul, Subalgebra.coe_add, pderiv_eq, Derivation.leibniz,
      smul_eq_mul])

lemma integralPderiv_pow_char (b : Fin j) (f : G.O) : pairingOrder G b (f ^ p) = 0 := by
  have : CharP (series j P) p := charP_of_injective_algebraMap (algebraMap P (series j P)).injective p
  apply Subtype.ext
  rw [coe_pairingOrder, SubmonoidClass.coe_pow, pderiv_eq, Derivation.leibniz_pow, nsmul_eq_mul,
    CharP.cast_eq_zero, zero_mul]
  rfl

lemma integralPderiv_uniformizer (b m : Fin j) : pairingOrder G b (G.u m) = if b = m then 1 else 0 := by
  classical
  apply Subtype.ext
  rw [coe_pairingOrder, G.u_eq, pderiv_eq, pderiv_X]
  split_ifs <;> simp_all

noncomputable def defect (b : Fin j) (f : G.O) : G.E :=
  coeff (Finsupp.single b 1) (G.taylor (G.ψ f)) - G.ψ (pairingOrder G b f)

lemma coeffDerivation_add (b : Fin j) (f g : G.O) : defect G b (f + g) = defect G b f + defect G b g := by
  simp only [defect, map_add, integralPderiv_add]; ring

lemma coeffDerivation_mul (b : Fin j) (f g : G.O) :
    defect G b (f * g) = G.ψ f * defect G b g + G.ψ g * defect G b f := by
  unfold defect; rw [map_mul G.ψ f g, derivation_mul, integralPderiv_mul, map_add, map_mul, map_mul]; ring

lemma coeffDerivation_pow_char (b : Fin j) (f : G.O) : defect G b (f ^ p) = 0 := by
  unfold defect; rw [map_pow G.ψ, derivation_pow_char, integralPderiv_pow_char, map_zero, sub_zero]

lemma coeffDerivation_one (b : Fin j) : defect G b 1 = 0 := by
  simpa using coeffDerivation_pow_char G b 1

lemma coeffDerivation_zero (b : Fin j) : defect G b 0 = 0 := by
  have := coeffDerivation_add G b 0 0
  rw [add_zero] at this
  linear_combination -this

lemma coeffDerivation_uniformizer (b m : Fin j) : defect G b (G.u m) = 0 := by
  classical
  simp only [defect, G.taylor_unit, integralPderiv_uniformizer, map_add, coeff_single_C, zero_add, coeff_X]
  by_cases h : b = m
  · subst h; simp
  · rw [if_neg, if_neg h, map_zero, sub_zero]
    intro h'; exact h (Finsupp.single_left_injective one_ne_zero h')

lemma coeffDerivation_monomial (b : Fin j) (e : Fin j → ℕ) : defect G b (∏ m, G.u m ^ e m) = 0 := by
  refine Finset.prod_induction _ (fun x => defect G b x = 0) (fun x y hx hy => ?_) (coeffDerivation_one G b)
    (fun m _ => ?_)
  · rw [coeffDerivation_mul, hx, hy]; ring
  · induction e m with
    | zero => simpa using coeffDerivation_one G b
    | succ n ih => rw [pow_succ, coeffDerivation_mul, ih, coeffDerivation_uniformizer]; ring

theorem coeffDerivation_eq_zero (b : Fin j) (f : G.O) : defect G b f = 0 := by
  obtain ⟨g, hg, hf⟩ := decomposition_eq (p := p) (f : series j P) ((G.O_eq _).1 f.2)
  let gO : (Fin j → Fin p) → G.O := fun I => ⟨g I, (G.O_eq _).2 (hg I)⟩
  have hfO : f = ∑ I, (∏ m, G.u m ^ (I m : ℕ)) * gO I ^ p := by
    apply Subtype.ext
    rw [hf]
    simp [gO, G.u_eq]
  rw [hfO]
  refine Finset.sum_induction _ (fun x => defect G b x = 0) (fun x y hx hy => ?_) (coeffDerivation_zero G b)
    (fun I _ => ?_)
  · rw [coeffDerivation_add, hx, hy, add_zero]
  · rw [coeffDerivation_mul, coeffDerivation_pow_char, coeffDerivation_monomial]; ring

theorem coeff_taylorExpansion_comp (b : Fin j) (f : G.O) :
    coeff (Finsupp.single b 1) (G.taylor (G.ψ f)) = G.ψ (pairingOrder G b f) :=
  sub_eq_zero.1 (coeffDerivation_eq_zero G b f)

noncomputable def jacobianOrder (U : Fin j → G.O) : G.O := (Matrix.of fun a b => pairingOrder G b (U a)).det

lemma coe_integralJacobian (U : Fin j → G.O) : (jacobianOrder G U : series j P) = jacobian fun a => (U a : series j P) := by
  unfold jacobianOrder jacobian
  have := RingHom.map_det (G.O.val : G.O →ₐ[P] series j P).toRingHom (Matrix.of fun a b => pairingOrder G b (U a))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  rw [this]
  congr 1

lemma linearPart_taylor (U : Fin j → G.O) : linearPart (fun a => G.taylor (G.ψ (U a))) = G.ψ (jacobianOrder G U) := by
  unfold linearPart jacobianOrder
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, coeff_taylorExpansion_comp]

lemma norm_linearPart_taylor (U : Fin j → G.O) :
    ‖linearPart (fun a => G.taylor (G.ψ (U a)))‖ = supNorm (jacobian fun a => (U a : series j P)) := by
  rw [linearPart_taylor, G.iso, coe_integralJacobian]

lemma norm_linearPart_le_linearPart_taylor (U : Fin j → G.O) :
    ‖linearPart fun a => (U a : series j P)‖ ≤ ‖linearPart (fun a => G.taylor (G.ψ (U a)))‖ := by
  rw [norm_linearPart_taylor, ← constantCoeff_jacobian, ← coeff_zero_eq_constantCoeff_apply]
  refine norm_coeff_le_supNorm ?_ 0
  rw [← coe_integralJacobian]
  exact (G.O_eq _).1 (jacobianOrder G U).2

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerDefect
