import LargeCharacteristic.Descent.Defs
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Foundations.WeightedReesRing
import LargeCharacteristic.Descent.LiftOptimal
import LargeCharacteristic.LocalInvariant.Admissible
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.LocalInvariant.Multiplicity
import LargeCharacteristic.LocalInvariant.GaugeCentre
import LargeCharacteristic.LocalInvariant.RingEquivTransport

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

def vertexWeightZero {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) : Fin e ⊕ Fin f → ℝ :=
  Sum.elim (fun j => (((n j : ℚ) / N : ℚ) : ℝ)) fun _ => 0

theorem vertexWeightZero_nonneg {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) (s : Fin e ⊕ Fin f) :
    0 ≤ vertexWeightZero (f := f) n N s := by
  rcases s with j | t
  · simp only [vertexWeightZero, Sum.elim_inl]
    exact_mod_cast div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simp [vertexWeightZero]

def vertexWeight {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) : Option (Fin e ⊕ Fin f) → ℝ :=
  fun s => s.elim 0 (vertexWeightZero n N)

theorem vertexWeight_nonneg {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) (s : Option (Fin e ⊕ Fin f)) :
    0 ≤ vertexWeight (f := f) n N s := by
  rcases s with _ | s
  · simp [vertexWeight]
  · exact vertexWeightZero_nonneg n N s

abbrev vertexMap {O : Type*} [CommRing O] {m e : ℕ} {x : Fin m → O} {Y : Fin e → O} {N : ℕ}
    {n : Fin e → ℕ} (o : Ideal (vertexAlgebra x Y N n)) [o.IsPrime]
    [IsNoetherianRing (vertexAlgebra x Y N n)] :
    vertexAlgebra x Y N n →+* Completion (Localization.AtPrime o) :=
  (algebraMap (Localization.AtPrime o) (Completion (Localization.AtPrime o))).comp
    (algebraMap (vertexAlgebra x Y N n) (Localization.AtPrime o))

section Scaling

variable {κ : Type*} [Field κ] {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) {ι : Type*}

theorem vertex_scaled_admissible_initialSystem (hN : 0 < N)
    (F₀ : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) κ) ι)
    (hF₀ : F₀.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)))
    (F : MonicSystem (MvPowerSeries (Option (Fin e ⊕ Fin f)) κ) ι) (hdeg : F.deg = F₀.deg)
    (hF : ∀ i, ∀ l ≤ F₀.deg,
      MvPowerSeries.subst (weightedReesSubstVars κ (Fin f) n) ((F₀.f i).coeff l) =
        MvPowerSeries.X none ^ (N * (F₀.deg - l)) * (F.f i).coeff l) :
    F.Admissible 0 (Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N)) ∧
      F.map (weightedReesEps κ (Fin e) (Fin f)) = F₀.initialSystem (vertexWeightZero n N) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN

  have hkey : ∀ i, ∀ l ≤ F₀.deg, ∀ (c : Fin e ⊕ Fin f →₀ ℕ) (t : ℕ),
      MvPowerSeries.coeff (c.optionElim t) ((F.f i).coeff l) =
        if t + N * (F₀.deg - l) = weightedReesWt n c then
          MvPowerSeries.coeff c ((F₀.f i).coeff l) else 0 := by
    intro i l hl c t
    have h1 := congrArg (MvPowerSeries.coeff (c.optionElim (t + N * (F₀.deg - l)))) (hF i l hl)
    rw [weightedRees_coeff_subst] at h1
    rw [h1]
    have hsplit : c.optionElim (t + N * (F₀.deg - l)) =
        Finsupp.single none (N * (F₀.deg - l)) + c.optionElim t := by
      ext o
      cases o <;> simp [add_comm]
    rw [hsplit, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_add_monomial_mul, one_mul]

  have hw0 : ∀ c : Fin e ⊕ Fin f →₀ ℕ,
      exponentWeight (vertexWeightZero n N) c = (weightedReesWt n c : ℝ) / N := by
    intro c
    unfold exponentWeight weightedReesWt
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with j | t
    · simp [vertexWeightZero, mul_div_assoc]
    · simp [vertexWeightZero]
  have hwv : ∀ (c : Fin e ⊕ Fin f →₀ ℕ) (t : ℕ),
      exponentWeight (vertexWeight n N) (c.optionElim t) = exponentWeight (vertexWeightZero n N) c := by
    intro c t
    unfold exponentWeight
    rw [Fintype.sum_option]
    simp [vertexWeight]
  have hsurj : ∀ β : Option (Fin e ⊕ Fin f) →₀ ℕ, β = (Finsupp.some β).optionElim (β none) := by
    intro β
    ext o
    cases o <;> simp
  have hmem0 : ∀ (a : ℝ) (g : MvPowerSeries (Fin e ⊕ Fin f) κ),
      g ∈ (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)).ideal a ↔
        ∀ b, MvPowerSeries.coeff b g ≠ 0 → a ≤ exponentWeight (vertexWeightZero n N) b :=
    fun a g => (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)).mem_ideal_iff
      (φ := AlgEquiv.refl) (fun _ => rfl) a g
  have hmemv : ∀ (a : ℝ) (g : MvPowerSeries (Option (Fin e ⊕ Fin f)) κ),
      g ∈ (Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N)).ideal a ↔
        ∀ b, MvPowerSeries.coeff b g ≠ 0 → a ≤ exponentWeight (vertexWeight n N) b :=
    fun a g => (Centre.standard (vertexWeight n N) (vertexWeight_nonneg n N)).mem_ideal_iff
      (φ := AlgEquiv.refl) (fun _ => rfl) a g
  refine ⟨⟨fun s => ?_, fun i l hl1 hl2 => ?_⟩, ?_⟩
  · rcases s with _ | s
    · norm_num [vertexWeight, Centre.standard]
    · exact hF₀.1 s
  · rw [hdeg] at hl2 ⊢
    have h0 := hF₀.2 i l hl1 hl2
    simp only [Pi.zero_apply, Polynomial.taylor_zero] at h0 ⊢
    rw [hmemv]
    intro β hβ
    rw [hsurj β, hkey i (F₀.deg - l) (Nat.sub_le _ _)] at hβ
    split_ifs at hβ with h
    · rw [hsurj β, hwv]
      exact (hmem0 _ _).mp h0 _ hβ
    · exact absurd rfl hβ
  ·
    have ext : ∀ A B : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) κ) ι,
        A.deg = B.deg → A.f = B.f → A = B := by
      rintro ⟨d1, f1, _, _, _⟩ ⟨d2, f2, _, _, _⟩ h1 h2
      simp only at h1 h2
      subst h1 h2
      rfl
    refine ext _ _ hdeg (funext fun i => Polynomial.ext fun m => ?_)
    simp only [MonicSystem.map_f, Polynomial.coeff_map, MonicSystem.initialSystem,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow]
    rcases lt_trichotomy m F₀.deg with hm | hm | hm
    · rw [if_neg hm.ne, zero_add, Finset.sum_eq_single ⟨m, hm⟩ (fun j _ hj => by
        rw [if_neg]
        exact fun h => hj (Fin.ext h.symm)) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      refine MvPowerSeries.ext fun c => ?_
      rw [weightedReesEps_coeff, hkey i m hm.le c 0]
      show _ = if exponentWeight (vertexWeightZero n N) c = (F₀.deg : ℝ) - ((m : ℕ) : ℝ)
        then MvPowerSeries.coeff c ((F₀.f i).coeff m) else 0
      have hiff : (0 + N * (F₀.deg - m) = weightedReesWt n c) ↔
          exponentWeight (vertexWeightZero n N) c = (F₀.deg : ℝ) - ((m : ℕ) : ℝ) := by
        rw [hw0, zero_add, div_eq_iff hNpos.ne']
        have hcast : ((N * (F₀.deg - m) : ℕ) : ℝ) = ((F₀.deg : ℝ) - (m : ℝ)) * N := by
          push_cast [Nat.cast_sub hm.le]
          ring
        constructor
        · intro h
          rw [← h, hcast]
        · intro h
          exact_mod_cast hcast.trans h.symm
      by_cases h : 0 + N * (F₀.deg - m) = weightedReesWt n c
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · subst hm
      rw [if_pos rfl, Finset.sum_eq_zero (fun j _ => by rw [if_neg (Nat.ne_of_gt j.2)])]
      have h1 : (F.f i).coeff F₀.deg = 1 := by
        rw [← hdeg, ← F.natDegree_eq i]
        exact (F.monic i).coeff_natDegree
      rw [h1, map_one, add_zero]
    · rw [if_neg hm.ne', zero_add, Finset.sum_eq_zero (fun j _ => by
        rw [if_neg]
        exact fun h => absurd (h ▸ j.2) (not_lt.mpr hm.le))]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.natDegree_eq i, hdeg]; exact hm),
        map_zero]

end Scaling

section Lift

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]
  {m e f : ℕ} (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

theorem vertex_lift_projection (g : Gauge (d + 2)) (hg : g.Good p) (hO : EFTLocal k d O)
    (hN : 0 < N)
    (hL : IsInvariantLift (mu O) (ideal g O) (centre g O) x Y u fun j => (n j : ℚ) / N) :
    ∃ (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
      (F : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) (Fin m)),
      IsReductionProjection (Completion O) φ ∧
      (∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) ∧
      (∀ t, φ (MvPowerSeries.X (Sum.inr t)) = algebraMap O (Completion O) (u t)) ∧
      Function.Surjective
        (MvPolynomial.eval₂Hom φ fun i => algebraMap O (Completion O) (x i)) ∧
      IsCharacteristicSystem (Completion O) φ (fun i => algebraMap O (Completion O) (x i)) F ∧
      F.IsOptimal g 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) ∧
      projectionRank (Completion O) φ = mu O := by
  classical
  obtain ⟨F, σ, hφX, hFw, ⟨hm, hFx⟩, hpsi⟩ :=
    exists_optimal_weightedProjection_of_lift (p := p) g hg hO x Y u (fun j => (n j : ℚ) / N) hL
  have hD : IsClassDD (Completion O) := isClassDD_completion p hO
  obtain ⟨-, -, -, hdim, -, -, -⟩ := hL
  have : CharP O p := charP_of_injective_ringHom (algebraMap k O).injective p
  have hdimD : ringKrullDim (Completion O) = ((e + f : ℕ) : WithBot ℕ∞) :=
    (completion_ringKrullDim O p).trans hdim
  have hef : e + f ≤ d + 1 := by
    have h2 := hO.dim_le
    rw [hdim] at h2
    exact_mod_cast h2
  have hdimN : ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [hdimD]
    exact_mod_cast (by omega : e + f < d + 2)

  set κ := ResidueField (Completion O)
  let ρ : MvPowerSeries (Fin e ⊕ Fin f) κ ≃ₐ[κ] MvPowerSeries (Fin F.n) κ :=
    MvPowerSeries.renameEquiv κ σ.symm
  let φ' : MvPowerSeries (Fin e ⊕ Fin f) κ →+* Completion O := F.φ.comp (ρ : _ →+* _)
  have hρX : ∀ s, ρ (MvPowerSeries.X s) = MvPowerSeries.X (σ.symm s) := fun s =>
    MvPowerSeries.rename_X _ s
  have hφ'X : ∀ s, φ' (MvPowerSeries.X s) = algebraMap O (Completion O) (Sum.elim Y u s) := by
    intro s
    show F.φ (ρ (MvPowerSeries.X s)) = _
    rw [hρX, hφX, Equiv.apply_symm_apply]
  let x' : Fin m → Completion O := fun i => algebraMap O (Completion O) (x i)
  have hx' : ∀ j, F.x j = x' (Fin.cast hm j) := by
    intro j
    have := hFx (Fin.cast hm j)
    simpa using this

  have hproj' : IsProjection (Completion O) φ' := by
    refine ⟨F.isProjection.injective.comp ρ.injective, ⟨fun a ha => ?_⟩, fun c => ?_, ?_⟩
    · have h1 := F.isProjection.isLocalHom.map_nonunit (ρ a) ha
      have h2 := h1.map (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ)
      simpa using h2
    · show IsLocalRing.residue (Completion O) (F.φ (ρ (MvPowerSeries.C c))) = c
      rw [show ρ (MvPowerSeries.C c) = MvPowerSeries.C c from MvPowerSeries.rename_C _ c]
      exact F.isProjection.residue_apply_C c
    · exact F.isProjection.finite.comp (RingHom.Finite.of_surjective _ ρ.surjective)
  have hsurj' : Function.Surjective (MvPolynomial.eval₂Hom φ' x') := by
    intro z
    obtain ⟨q, hq⟩ := F.surjective_eval z
    refine ⟨MvPolynomial.map (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ)
      (MvPolynomial.rename (Fin.cast hm) q), ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, MvPolynomial.eval₂_rename, ← hq,
      MvPolynomial.coe_eval₂Hom]
    congr 1
    · refine RingHom.ext fun v => ?_
      show F.φ (ρ (ρ.symm v)) = F.φ v
      rw [AlgEquiv.apply_symm_apply]
    · funext j
      exact (hx' j).symm

  let sys : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) κ) (Fin m) :=
    { deg := F.system.deg
      f := fun i => (F.system.f (Fin.cast hm.symm i)).map
        (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ)
      monic := fun i => (F.system.monic _).map _
      natDegree_eq := fun i => by
        rw [(F.system.monic _).natDegree_map, F.system.natDegree_eq]
      deg_pos := F.system.deg_pos }
  have hdomV : IsDomain (MvPowerSeries (Fin e ⊕ Fin f) κ) := NoZeroDivisors.to_isDomain _
  have hdomV' : IsDomain (MvPowerSeries (Fin F.n) κ) := NoZeroDivisors.to_isDomain _
  letI algρ : Algebra (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ) :=
    (ρ : MvPowerSeries (Fin e ⊕ Fin f) κ →+* MvPowerSeries (Fin F.n) κ).toAlgebra
  have hinjρ : Function.Injective
      (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ)) := ρ.injective
  have hbijρ : Function.Bijective
      (algebraMap (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ)) := ρ.bijective
  have hrankchar : projectionRank (Completion O) F.φ = projectionRank (Completion O) φ' ∧
      ∀ z, projectionCharpoly (Completion O) F.φ z =
        (projectionCharpoly (Completion O) φ' z).map (ClassDDTransport.fracMap hinjρ) := by
    let _ : Algebra (MvPowerSeries (Fin e ⊕ Fin f) κ) (Completion O) := φ'.toAlgebra
    let _ : Algebra (MvPowerSeries (Fin F.n) κ) (Completion O) := F.φ.toAlgebra
    have _ : IsScalarTower (MvPowerSeries (Fin e ⊕ Fin f) κ) (MvPowerSeries (Fin F.n) κ)
        (Completion O) := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hA : Module.Finite (MvPowerSeries (Fin e ⊕ Fin f) κ) (Completion O) := hproj'.finite
    have hA' : Module.Finite (MvPowerSeries (Fin F.n) κ) (Completion O) := F.isProjection.finite
    let β : Completion O ≃ₐ[MvPowerSeries (Fin e ⊕ Fin f) κ] Completion O :=
      { RingEquiv.refl (Completion O) with commutes' := fun _ => rfl }
    refine ⟨ClassDDTransport.genericRank_eq_of_bijective hbijρ β, fun z => ?_⟩
    rw [projectionCharpoly, projectionCharpoly, dif_pos hA', dif_pos hA]
    exact ClassDDTransport.genericCharpoly_eq_of_bijective hbijρ β z
  have hchar' : IsCharacteristicSystem (Completion O) φ' x' sys := by
    refine ⟨F.isCharacteristicSystem.deg_eq.trans hrankchar.1, fun i => ?_⟩
    apply Polynomial.map_injective _ (ClassDDTransport.fracMap hinjρ).injective
    rw [← hrankchar.2, show x' i = F.x (Fin.cast hm.symm i) from (hFx i).symm,
      ← F.isCharacteristicSystem.map_eq]
    show Polynomial.map _ (Polynomial.map _ ((F.system.f (Fin.cast hm.symm i)).map _)) = _
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun v => ?_
    simp only [RingHom.comp_apply]
    rw [ClassDDTransport.fracMap_algebraMap]
    exact congrArg (algebraMap (MvPowerSeries (Fin F.n) κ) (FractionRing (MvPowerSeries (Fin F.n) κ)))
      (ρ.apply_symm_apply v)

  have hredF := LocalInvariant.isReductionProjection_of_admissible hD F.isProjection F.surjective_eval
    F.isCharacteristicSystem F.admissible
  have hPI : projectionIdeal (Completion O) φ' = projectionIdeal (Completion O) F.φ := by
    unfold projectionIdeal
    congr 1
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨σ.symm s, by show F.φ (MvPowerSeries.X (σ.symm s)) = F.φ (ρ (MvPowerSeries.X s)); rw [hρX]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨σ t, ?_⟩
      show F.φ (ρ (MvPowerSeries.X (σ t))) = F.φ (MvPowerSeries.X t)
      rw [hρX, Equiv.symm_apply_apply]
  have hred' : IsReductionProjection (Completion O) φ' :=
    ⟨hproj', by rw [hPI]; exact hredF.exists_reduction⟩

  have hFw' : ∀ s, F.w s = vertexWeightZero (f := f) n N (σ s) := by
    intro s
    rw [hFw]
    rcases σ s with j | t
    · simp [vertexWeightZero]
    · simp [vertexWeightZero]
  have hFwc : F.w = vertexWeightZero (f := f) n N ∘ σ := funext hFw'

  have hmapIdeal : ∀ (l : ℝ) (a : MvPowerSeries (Fin F.n) κ),
      a ∈ (Centre.standard F.w F.w_nonneg).ideal l →
      ρ.symm a ∈ (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)).ideal l := by
    intro l a ha
    have h1 := Ideal.mem_map_of_mem
      (ρ.symm : MvPowerSeries (Fin F.n) κ →+* MvPowerSeries (Fin e ⊕ Fin f) κ) ha
    rw [Centre.ideal, Ideal.map_span] at h1
    refine (Ideal.span_mono ?_) h1
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b.mapDomain σ, ?_, ?_⟩
    · show l ≤ exponentWeight (vertexWeightZero n N) (b.mapDomain σ)
      have hw : exponentWeight (vertexWeightZero (f := f) n N) (b.mapDomain σ) =
          exponentWeight F.w b := by
        unfold exponentWeight
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finsupp.mapDomain_apply_of_injective σ.injective, hFw']
      rw [hw]
      exact hb
    · show familyMonomial MvPowerSeries.X (b.mapDomain σ) =
        ρ.symm (familyMonomial MvPowerSeries.X b)
      unfold familyMonomial
      rw [map_prod, ← Equiv.prod_comp σ]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [map_pow, Finsupp.mapDomain_apply_of_injective σ.injective]
      congr 1
      show MvPowerSeries.X (σ s) = MvPowerSeries.rename (σ.symm.symm) (MvPowerSeries.X s)
      rw [MvPowerSeries.rename_X]
      rfl
  have hadm' : sys.Admissible 0
      (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) := by
    refine ⟨fun t => ?_, fun i l hl1 hl2 => ?_⟩
    · show vertexWeightZero n N t ≤ 1
      rw [← Equiv.apply_symm_apply σ t, ← hFw']
      exact F.admissible.1 _
    · have h0 := F.admissible.2 (Fin.cast hm.symm i) l hl1 hl2
      simp only [Pi.zero_apply, Polynomial.taylor_zero] at h0 ⊢
      show ((F.system.f (Fin.cast hm.symm i)).map _).coeff (F.system.deg - l) ∈ _
      rw [Polynomial.coeff_map]
      exact hmapIdeal _ _ h0
  have : CharP (Completion O) p :=
    charP_of_injective_ringHom ((algebraMap O (Completion O)).comp (algebraMap k O)).injective p
  have : CharP (ResidueField (Completion O)) p :=
    charP_of_injective_ringHom ((IsLocalRing.residue (Completion O)).comp
      ((algebraMap O (Completion O)).comp (algebraMap k O))).injective p
  have hinv := ClassDD.inv_eq_inv hD g hg hdimN hred' hsurj' hchar'
  have hopt : sys.IsOptimal g 0
      (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)) := by
    refine ⟨hadm', ?_⟩
    rw [← hinv]
    show ENNReal.ofReal (g.psi (vertexWeightZero n N)) = inv g O
    rw [← hpsi, hFwc, LocalInvariant.psi_comp_equiv]
  refine ⟨φ', sys, hred', fun j => ?_, fun t => ?_, hsurj', hchar', hopt,
    ClassDD.projectionRank_eq_mu hD hred'⟩
  · rw [hφ'X]
    rfl
  · rw [hφ'X]
    rfl

end Lift

end Descent

end LargeCharacteristic

end
