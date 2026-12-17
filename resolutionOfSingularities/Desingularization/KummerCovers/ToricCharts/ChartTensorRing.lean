import Desingularization.KummerCovers.ToricCharts.CongruenceLattice
import Desingularization.KummerCovers.ToricCharts.ToricModelQuotient
import Desingularization.KummerCovers.ToricCharts.IntegralClosureOfEtale

open TensorProduct

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

section

variable {R S₁ S₂ X : Type*} [CommRing R] [CommRing S₁] [CommRing S₂] [CommRing X] [Algebra R S₁] [Algebra R S₂]

noncomputable def tensorLift (f : S₁ →+* X) (g : S₂ →+* X) (h : ∀ r, f (algebraMap R S₁ r) = g (algebraMap R S₂ r)) :
    S₁ ⊗[R] S₂ →+* X :=
  letI : Algebra R X := (f.comp (algebraMap R S₁)).toAlgebra
  (Algebra.TensorProduct.lift (S := R) (⟨f, fun _ => rfl⟩ : S₁ →ₐ[R] X) (⟨g, fun r => (h r).symm⟩ : S₂ →ₐ[R] X)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorLift_tmul (f : S₁ →+* X) (g : S₂ →+* X) (h : ∀ r, f (algebraMap R S₁ r) = g (algebraMap R S₂ r))
    (a : S₁) (b : S₂) : tensorLift f g h (a ⊗ₜ b) = f a * g b := by
  simp [tensorLift, Algebra.TensorProduct.lift_tmul]

end

variable {O : Type u} [CommRing O] {O' : Type u} [CommRing O'] [Algebra O O'] {A : Type u} [CommRing A] [Algebra O A]

structure BezoutChartData (ϖ : O) (ϖ' : O') (m : ℕ) {r s d : ℕ} (a' : Fin r → ℕ) (u : Aˣ) (x : Fin r → A) (y : Fin s → A)
    (v : Fin r → (KummerCover d u)ˣ) (Mi : Fin r → ℕ) (M : ℕ) (c : Fin r → ℤ) : Prop where
  hM : ∀ i, a' i * Mi i = M
  hMi : ∀ i, 0 < Mi i
  ha : ∀ i, 0 < a' i
  hc : ∑ i, c i * (a' i : ℤ) = 1
  hd : 0 < d
  hdM : d * M = m
  he : algebraMap O O' ϖ = ϖ' ^ m
  hx : algebraMap O A ϖ = u * ∏ i, x i ^ (d * a' i)
  hv : ∏ i, (v i : KummerCover d u) ^ a' i = AdjoinRoot.root _
  hφ : ∀ p ∈ Ideal.span {modelRel s d a' ϖ}, chartMap (algebraMap O A) u x y v p = 0
  het : (Ideal.Quotient.lift (Ideal.span {modelRel s d a' ϖ}) (chartMap (algebraMap O A) u x y v) hφ).Etale

variable {ϖ : O} {ϖ' : O'} {m r s d : ℕ} {a' : Fin r → ℕ} {u : Aˣ} {x : Fin r → A} {y : Fin s → A}
  {v : Fin r → (KummerCover d u)ˣ} {Mi : Fin r → ℕ} {M : ℕ} {c : Fin r → ℤ}
  (H : BezoutChartData ϖ ϖ' m a' u x y v Mi M c)

abbrev Ps (_ : BezoutChartData ϖ ϖ' m a' u x y v Mi M c) : Type u := ModelPoly O r s ⧸ Ideal.span {modelRel s d a' ϖ}

abbrev As (_ : BezoutChartData ϖ ϖ' m a' u x y v Mi M c) : Type u := KummerCover d u

noncomputable abbrev Qc (_ : BezoutChartData ϖ ϖ' m a' u x y v Mi M c) : AddSubmonoid (Fin (latticeRank Mi a' c) → ℤ) :=
  monomialCone (nr Mi a' c)

noncomputable abbrev Ts (H : BezoutChartData ϖ ϖ' m a' u x y v Mi M c) : Type u :=
  ToricModel O' (monomialCone (nr Mi a' c)) ⟨q₀ Mi a' c H.hc, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_oneGen Mi a' c H.hc)⟩ s ϖ'

noncomputable abbrev Bs : Type u := AddMonoidAlgebra O' (monomialCone (nr Mi a' c)) ⧸
  Ideal.span {(AddMonoidAlgebra.single (⟨q₀ Mi a' c H.hc, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_oneGen Mi a' c H.hc)⟩ : monomialCone (nr Mi a' c))
    (1 : O') - algebraMap O' (AddMonoidAlgebra O' (monomialCone (nr Mi a' c))) ϖ')}

noncomputable def cT : Bs H →+* Ts H := MvPolynomial.C

noncomputable def zT (j : Fin s) : Ts H := MvPolynomial.X j

noncomputable def chi : Multiplicative (Qc H) →* Ts H :=
  ((cT H).comp (Ideal.Quotient.mk _)).toMonoidHom.comp (AddMonoidAlgebra.of O' (monomialCone (nr Mi a' c)))

theorem character_apply (q : Qc H) : chi H (Multiplicative.ofAdd q) =
    cT H (Ideal.Quotient.mk _ (AddMonoidAlgebra.single q 1)) := rfl

noncomputable def q₀Q : Qc H := ⟨q₀ Mi a' c H.hc, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_oneGen Mi a' c H.hc)⟩

noncomputable def εQ (i : Fin r) : Qc H := ⟨ε Mi a' c H.hM i, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.basisGen_mem_coneMonoid Mi a' c H.hM i⟩

theorem character_oneGen : chi H (Multiplicative.ofAdd (q₀Q H)) = algebraMap O' (Ts H) ϖ' := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.character_apply]
  change MvPolynomial.C _ = MvPolynomial.C (algebraMap O' (Bs H) ϖ')
  congr 1
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
  exact Ideal.subset_span rfl

theorem algebraMap_toricAlgebra (o : O') :
    algebraMap O' (Ts H) o = cT H (Ideal.Quotient.mk _ (AddMonoidAlgebra.single 0 o)) := rfl

theorem character_mul_pow_eq_of_add_nsmul_eq (q : Qc H) (N j : ℕ) (k : Fin r → ℕ)
    (h : (q : Fin (latticeRank Mi a' c) → ℤ) + N • q₀ Mi a' c H.hc = j • q₀ Mi a' c H.hc + ∑ i, k i • ε Mi a' c H.hM i) :
    chi H (Multiplicative.ofAdd q) * algebraMap O' (Ts H) ϖ' ^ N =
      algebraMap O' (Ts H) ϖ' ^ j * ∏ i, chi H (Multiplicative.ofAdd (εQ H i)) ^ k i := by
  have e : Multiplicative.ofAdd q * Multiplicative.ofAdd (q₀Q H) ^ N =
      Multiplicative.ofAdd (q₀Q H) ^ j * ∏ i, Multiplicative.ofAdd (εQ H i) ^ k i := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_pow, toAdd_prod, toAdd_ofAdd]
    apply Subtype.ext
    push_cast
    simpa [q₀Q, εQ] using h
  have := congrArg (chi H) e
  simpa only [map_mul, map_pow, map_prod, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.character_oneGen] using this

theorem prod_character_basisGen_pow (k : Fin r → ℕ) (j : ℕ)
    (h : ∑ i, k i • ε Mi a' c H.hM i = j • q₀ Mi a' c H.hc) :
    ∏ i, chi H (Multiplicative.ofAdd (εQ H i)) ^ k i = algebraMap O' (Ts H) ϖ' ^ j := by
  have := character_mul_pow_eq_of_add_nsmul_eq H 0 j 0 k (by simpa using h.symm)
  simp only [ofAdd_zero, map_one, pow_zero, one_mul] at this
  exact this.symm

noncomputable def modelPolyMap : ModelPoly O r s →+* Ts H :=
  MvPolynomial.eval₂Hom ((algebraMap O' (Ts H)).comp (algebraMap O O'))
    (Sum.elim (fun i => chi H (Multiplicative.ofAdd (εQ H i))) (zT H))

theorem modelPolyMap_C (o : O) : modelPolyMap H (MvPolynomial.C o) = algebraMap O' (Ts H) (algebraMap O O' o) :=
  MvPolynomial.eval₂Hom_C _ _ _

theorem modelPolyMap_X_inl (i : Fin r) : modelPolyMap H (MvPolynomial.X (Sum.inl i)) = chi H (Multiplicative.ofAdd (εQ H i)) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem modelPolyMap_X_inr (j : Fin s) : modelPolyMap H (MvPolynomial.X (Sum.inr j)) = zT H j :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem modelPolyMap_modelRel : modelPolyMap H (modelRel s d a' ϖ) = 0 := by
  have h1 : ∑ i, (d * a' i) • ε Mi a' c H.hM i = m • q₀ Mi a' c H.hc := by
    simp only [mul_smul]
    rw [← Finset.smul_sum, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.sum_smul_basisGen Mi a' c H.hM H.hc, ← mul_smul, H.hdM]
  rw [modelRel, map_sub, map_prod, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_C]
  simp only [map_pow, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_X_inl]
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.prod_character_basisGen_pow H _ m h1, H.he, map_pow, sub_self]

noncomputable def θ : Ps H →+* Ts H :=
  Ideal.Quotient.lift _ (modelPolyMap H) (fun p hp => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    rw [map_mul, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_modelRel, mul_zero])

noncomputable def φ : Ps H →+* As H :=
  Ideal.Quotient.lift (Ideal.span {modelRel s d a' ϖ}) (chartMap (algebraMap O A) u x y v) H.hφ

noncomputable instance : Algebra (Ps H) (Ts H) := (θ H).toAlgebra

noncomputable instance : Algebra (Ps H) (As H) := (φ H).toAlgebra

theorem modelQuotMap_mk (p : ModelPoly O r s) : θ H (Ideal.Quotient.mk _ p) = modelPolyMap H p := Ideal.Quotient.lift_mk _ _ _

theorem chartQuotMap_mk (p : ModelPoly O r s) : φ H (Ideal.Quotient.mk _ p) = chartMap (algebraMap O A) u x y v p :=
  Ideal.Quotient.lift_mk _ _ _

noncomputable def vA (i : Fin r) : As H := (v i : KummerCover d u)

instance : Algebra.Etale (Ps H) (As H) := RingHom.etale_algebraMap.1 H.het

abbrev Cs : Type u := Ts H ⊗[Ps H] As H

noncomputable def ιT : Ts H →+* Cs H := Algebra.TensorProduct.includeLeftRingHom

noncomputable def ιA : As H →+* Cs H := Algebra.TensorProduct.includeRight.toRingHom

theorem toricInclusion_apply (t : Ts H) : ιT H t = t ⊗ₜ 1 := rfl

theorem adjoinInclusion_apply (b : As H) : ιA H b = 1 ⊗ₜ b := rfl

theorem toricInclusion_modelQuotMap (p : Ps H) : ιT H (θ H p) = ιA H (φ H p) := by
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_apply, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.adjoinInclusion_apply]
  change algebraMap (Ps H) (Ts H) p ⊗ₜ[Ps H] (1 : As H) = (1 : Ts H) ⊗ₜ[Ps H] algebraMap (Ps H) (As H) p
  rw [Algebra.algebraMap_eq_smul_one (A := Ts H) p, Algebra.algebraMap_eq_smul_one (A := As H) p,
    TensorProduct.smul_tmul]

theorem toricInclusion_character_basisGen (i : Fin r) :
    ιT H (chi H (Multiplicative.ofAdd (εQ H i))) = ιA H (vA H i * AdjoinRoot.of _ (x i)) := by
  have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_modelQuotMap H (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl i)))
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelQuotMap_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.chartQuotMap_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_X_inl, chartMap, MvPolynomial.eval₂Hom_X'] at this
  exact this

theorem toricInclusion_smoothCoord (j : Fin s) : ιT H (zT H j) = ιA H (AdjoinRoot.of _ (y j)) := by
  have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_modelQuotMap H (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr j)))
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelQuotMap_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.chartQuotMap_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_X_inr, chartMap, MvPolynomial.eval₂Hom_X'] at this
  exact this

theorem toricInclusion_algebraMap (o : O) :
    ιT H (algebraMap O' (Ts H) (algebraMap O O' o)) = ιA H (AdjoinRoot.of _ (algebraMap O A o)) := by
  have := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_modelQuotMap H (Ideal.Quotient.mk _ (MvPolynomial.C o))
  rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelQuotMap_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.chartQuotMap_mk, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.modelPolyMap_C, chartMap, MvPolynomial.eval₂Hom_C] at this
  exact this

noncomputable def α : A ⊗[O] O' →+* Cs H :=
  tensorLift ((ιA H).comp (AdjoinRoot.of _)) ((ιT H).comp (algebraMap O' (Ts H)))
    (fun o => (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.toricInclusion_algebraMap H o).symm)

theorem baseMap_tmul (a : A) (o : O') :
    α H (a ⊗ₜ o) = ιA H (AdjoinRoot.of _ a) * ιT H (algebraMap O' (Ts H) o) := by
  rw [α, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.tensorLift_tmul]; rfl

theorem baseMap_tmul_one (a : A) : α H (a ⊗ₜ 1) = ιA H (AdjoinRoot.of _ a) := by
  simp only [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_tmul, map_one, mul_one]

theorem baseMap_one_tmul (o : O') : α H (1 ⊗ₜ o) = ιT H (algebraMap O' (Ts H) o) := by
  simp only [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_tmul, map_one, one_mul]

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
