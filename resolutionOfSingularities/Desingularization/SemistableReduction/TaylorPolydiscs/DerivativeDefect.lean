import Desingularization.SemistableReduction.TaylorPolydiscs.LinearPartJacobian
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect

section
variable {j p : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [CharP P p] [PerfectRing P p]

noncomputable def exponentVector (I : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

omit [CharP P p] [PerfectRing P p] in
lemma prod_X_pow_eq_monomial (e : Fin j → ℕ) :
    (∏ m, X m ^ e m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = monomial (Finsupp.equivFunOnFinite.symm e) (1 : P) := by
  classical
  have key : ∀ s : Finset (Fin j),
      (monomial (∑ m ∈ s, Finsupp.single m (e m)) (1 : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∏ m ∈ s, X m ^ e m := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, X_pow_eq, monomial_mul_monomial, one_mul]
  rw [Finsupp.equivFunOnFinite_symm_eq_sum, key]

lemma norm_frobeniusEquiv_symm_le (x : P) {C : ℝ} (h : ‖x‖ ≤ C) :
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

theorem exists_sum_monomial_mul_pow_char (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ g : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
    (∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g I)) ∧ f = ∑ I, (∏ m, X m ^ (I m : ℕ)) * g I ^ p := by
  classical
  have : ExpChar P p := ExpChar.prime hp.out
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨C, hC⟩ := hf
  let h : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I K => coeff (p • K + exponentVector I) f
  let g : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => map (frobeniusEquiv P p).symm.toRingHom (h I)
  have hg : ∀ I, g I ^ p = expand p hp0 (h I) := by
    intro I
    rw [← map_frobenius_expand (p := p) (hp := hp0), map_expand, map_map]
    congr 1
    ext K
    simp [g, coeff_map]
  refine ⟨g, fun I => ⟨max 1 C, fun K => norm_frobeniusEquiv_symm_le _ (hC _)⟩, ?_⟩
  ext M
  rw [map_sum]
  simp_rw [prod_X_pow_eq_monomial, coeff_monomial_mul, one_mul, hg]
  let I₀ : Fin j → Fin p := fun m => ⟨M m % p, Nat.mod_lt _ hp.out.pos⟩
  rw [Finset.sum_eq_single I₀]
  · have hle : Finsupp.equivFunOnFinite.symm (fun m => ((I₀ m : Fin p) : ℕ)) ≤ M := fun m => by
      simp [I₀]; exact Nat.mod_le _ _
    rw [if_pos hle]
    let K₀ : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => M m / p
    have hK : M - Finsupp.equivFunOnFinite.symm (fun m => ((I₀ m : Fin p) : ℕ)) = p • K₀ := by
      ext m; simp [K₀, I₀]; have := Nat.div_add_mod (M m) p; omega
    rw [hK, coeff_expand_smul]
    show coeff M f = coeff (p • K₀ + exponentVector I₀) f
    have hM : p • K₀ + exponentVector I₀ = M := by
      ext m; simp [K₀, I₀, exponentVector]; have := Nat.div_add_mod (M m) p; omega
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
  [PerfectRing P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma charP_E : CharP G.E p :=
  charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p

lemma supp_one_of_constantCoeff_eq_zero {σ : Type} {R : Type u} [NormedField R] {g : MvPowerSeries σ R}
    (h : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := fun J hJ => by
  have : J = 0 := by simpa [Finsupp.degree_eq_zero_iff] using Nat.lt_one_iff.1 hJ
  subst this; simpa using h

lemma coeff_single_one_C {R : Type u} [CommRing R] (b : Fin j) (c : R) :
    coeff (Finsupp.single b 1) (C c : MvPowerSeries (Fin j) R) = 0 := by
  rw [coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]

lemma degree_single_one (b : Fin j) : (Finsupp.single b 1 : Fin j →₀ ℕ).degree = 1 := by
  simp [Finsupp.degree_single]

lemma constantCoeff_taylorExpansion_sub_C (x : G.E) : constantCoeff (G.taylor x - C x) = 0 := by
  rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma coeff_single_taylorExpansion_mul (b : Fin j) (x y : G.E) :
    coeff (Finsupp.single b 1) (G.taylor (x * y)) =
      x * coeff (Finsupp.single b 1) (G.taylor y) + y * coeff (Finsupp.single b 1) (G.taylor x) := by
  set rx := G.taylor x - C x with hrx
  set ry := G.taylor y - C y with hry
  have e : G.taylor (x * y) = C (x * y) + C x * ry + C y * rx + rx * ry := by
    rw [map_mul, map_mul C, hrx, hry]; ring
  have h2 : coeff (Finsupp.single b 1) (rx * ry) = 0 :=
    ((supp_one_of_constantCoeff_eq_zero (constantCoeff_taylorExpansion_sub_C G x)).mul (supp_one_of_constantCoeff_eq_zero (constantCoeff_taylorExpansion_sub_C G y))) _ (by rw [degree_single_one]; norm_num)
  rw [e, map_add, map_add, map_add, h2, coeff_single_one_C, coeff_C_mul, coeff_C_mul, hrx, hry,
    map_sub, map_sub, coeff_single_one_C, coeff_single_one_C]
  ring

lemma coeff_single_taylorExpansion_pow_char (b : Fin j) (x : G.E) : coeff (Finsupp.single b 1) (G.taylor (x ^ p)) = 0 := by
  have := charP_E G
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) p := charP_of_injective_algebraMap (algebraMap G.E (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)).injective p
  set r := G.taylor x - C x with hr
  have e : G.taylor x = C x + r := by rw [hr]; ring
  rw [map_pow, e, add_pow_char, ← map_pow, map_add, coeff_single_one_C]
  have := (supp_one_of_constantCoeff_eq_zero (constantCoeff_taylorExpansion_sub_C G x)).pow p
  rw [zero_add]
  exact this _ (by rw [degree_single_one, one_mul]; exact hp.out.one_lt)

noncomputable def partialDeriv (b : Fin j) (f : G.O) : G.O :=
  ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv ((G.O_eq _).1 f.2) b)⟩

lemma coe_partialDeriv (b : Fin j) (f : G.O) : (partialDeriv G b f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

lemma partialDeriv_add (b : Fin j) (f g : G.O) : partialDeriv G b (f + g) = partialDeriv G b f + partialDeriv G b g :=
  Subtype.ext (by simp only [coe_partialDeriv, Subalgebra.coe_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add])

lemma partialDeriv_mul (b : Fin j) (f g : G.O) : partialDeriv G b (f * g) = f * partialDeriv G b g + g * partialDeriv G b f :=
  Subtype.ext (by
    simp only [coe_partialDeriv, Subalgebra.coe_mul, Subalgebra.coe_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz,
      smul_eq_mul])

lemma partialDeriv_pow_char (b : Fin j) (f : G.O) : partialDeriv G b (f ^ p) = 0 := by
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective p
  apply Subtype.ext
  rw [coe_partialDeriv, SubmonoidClass.coe_pow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz_pow, nsmul_eq_mul,
    CharP.cast_eq_zero, zero_mul]
  rfl

lemma partialDeriv_coordinate (b m : Fin j) : partialDeriv G b (G.u m) = if b = m then 1 else 0 := by
  classical
  apply Subtype.ext
  rw [coe_partialDeriv, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_X]
  split_ifs <;> simp_all

noncomputable def derivativeDefect (b : Fin j) (f : G.O) : G.E :=
  coeff (Finsupp.single b 1) (G.taylor (G.ψ f)) - G.ψ (partialDeriv G b f)

lemma derivativeDefect_add (b : Fin j) (f g : G.O) : derivativeDefect G b (f + g) = derivativeDefect G b f + derivativeDefect G b g := by
  simp only [derivativeDefect, map_add, partialDeriv_add]; ring

lemma derivativeDefect_mul (b : Fin j) (f g : G.O) :
    derivativeDefect G b (f * g) = G.ψ f * derivativeDefect G b g + G.ψ g * derivativeDefect G b f := by
  unfold derivativeDefect; rw [map_mul G.ψ f g, coeff_single_taylorExpansion_mul, partialDeriv_mul, map_add, map_mul, map_mul]; ring

lemma derivativeDefect_pow_char (b : Fin j) (f : G.O) : derivativeDefect G b (f ^ p) = 0 := by
  unfold derivativeDefect; rw [map_pow G.ψ, coeff_single_taylorExpansion_pow_char, partialDeriv_pow_char, map_zero, sub_zero]

lemma derivativeDefect_one (b : Fin j) : derivativeDefect G b 1 = 0 := by
  simpa using derivativeDefect_pow_char G b 1

lemma derivativeDefect_zero (b : Fin j) : derivativeDefect G b 0 = 0 := by
  have := derivativeDefect_add G b 0 0
  rw [add_zero] at this
  linear_combination -this

lemma derivativeDefect_coordinate (b m : Fin j) : derivativeDefect G b (G.u m) = 0 := by
  classical
  simp only [derivativeDefect, G.taylor_coordinate, partialDeriv_coordinate, map_add, coeff_single_one_C, zero_add, coeff_X]
  by_cases h : b = m
  · subst h; simp
  · rw [if_neg, if_neg h, map_zero, sub_zero]
    intro h'; exact h (Finsupp.single_left_injective one_ne_zero h')

lemma derivativeDefect_prod_pow (b : Fin j) (e : Fin j → ℕ) : derivativeDefect G b (∏ m, G.u m ^ e m) = 0 := by
  refine Finset.prod_induction _ (fun x => derivativeDefect G b x = 0) (fun x y hx hy => ?_) (derivativeDefect_one G b)
    (fun m _ => ?_)
  · rw [derivativeDefect_mul, hx, hy]; ring
  · induction e m with
    | zero => simpa using derivativeDefect_one G b
    | succ n ih => rw [pow_succ, derivativeDefect_mul, ih, derivativeDefect_coordinate]; ring

theorem derivativeDefect_eq_zero (b : Fin j) (f : G.O) : derivativeDefect G b f = 0 := by
  obtain ⟨g, hg, hf⟩ := exists_sum_monomial_mul_pow_char (p := p) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ((G.O_eq _).1 f.2)
  let gO : (Fin j → Fin p) → G.O := fun I => ⟨g I, (G.O_eq _).2 (hg I)⟩
  have hfO : f = ∑ I, (∏ m, G.u m ^ (I m : ℕ)) * gO I ^ p := by
    apply Subtype.ext
    rw [hf]
    simp [gO, G.u_eq]
  rw [hfO]
  refine Finset.sum_induction _ (fun x => derivativeDefect G b x = 0) (fun x y hx hy => ?_) (derivativeDefect_zero G b)
    (fun I _ => ?_)
  · rw [derivativeDefect_add, hx, hy, add_zero]
  · rw [derivativeDefect_mul, derivativeDefect_pow_char, derivativeDefect_prod_pow]; ring

theorem coeff_single_taylorExpansion_psi_eq_partialDeriv (b : Fin j) (f : G.O) :
    coeff (Finsupp.single b 1) (G.taylor (G.ψ f)) = G.ψ (partialDeriv G b f) :=
  sub_eq_zero.1 (derivativeDefect_eq_zero G b f)

noncomputable def jacobian (U : Fin j → G.O) : G.O := (Matrix.of fun a b => partialDeriv G b (U a)).det

lemma coe_jacobian (U : Fin j → G.O) : (jacobian G U : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => (U a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold jacobian Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have := RingHom.map_det (G.O.val : G.O →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P).toRingHom (Matrix.of fun a b => partialDeriv G b (U a))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  rw [this]
  congr 1

lemma jacobianAtOrigin_taylorExpansion_psi (U : Fin j → G.O) : jacobianAtOrigin (fun a => G.taylor (G.ψ (U a))) = G.ψ (jacobian G U) := by
  unfold jacobianAtOrigin jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, coeff_single_taylorExpansion_psi_eq_partialDeriv]

lemma norm_jacobianAtOrigin_taylorExpansion_psi (U : Fin j → G.O) :
    ‖jacobianAtOrigin (fun a => G.taylor (G.ψ (U a)))‖ = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => (U a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  rw [jacobianAtOrigin_taylorExpansion_psi, G.iso, coe_jacobian]

lemma norm_jacobianAtOrigin_le_taylorExpansion_psi (U : Fin j → G.O) :
    ‖jacobianAtOrigin fun a => (U a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ ‖jacobianAtOrigin (fun a => G.taylor (G.ψ (U a)))‖ := by
  rw [norm_jacobianAtOrigin_taylorExpansion_psi, ← constantCoeff_jac, ← coeff_zero_eq_constantCoeff_apply]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ?_ 0
  rw [← coe_jacobian]
  exact (G.O_eq _).1 (jacobian G U).2

end

end Desingularization.SemistableReduction.UniversalPolydiscs.DerivativeDefect
