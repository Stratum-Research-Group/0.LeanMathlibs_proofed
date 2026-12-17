import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence

open IsLocalRing

def IsCotangentLinearIndependent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R) : Prop :=
  (∀ i, x i ∈ maximalIdeal R) ∧
    ∀ r : Fin k → R, ∑ i, r i * x i ∈ maximalIdeal R ^ 2 → ∀ i, r i ∈ maximalIdeal R

theorem sum_residue_smul_toCotangent {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) (r : Fin k → R) :
    ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent ⟨∑ i, r i * x i,
        Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hx i)⟩ := by
  have h1 : ∀ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ =
      (maximalIdeal R).toCotangent (r i • ⟨x i, hx i⟩) := by
    intro i
    change algebraMap R (ResidueField R) (r i) • _ = _
    rw [algebraMap_smul, map_smul]
  simp_rw [h1, ← map_sum]
  congr 1
  ext
  simp

theorem linearIndependent_toCotangent_iff {R : Type*} [CommRing R] [IsLocalRing R] {k : ℕ} (x : Fin k → R)
    (hx : ∀ i, x i ∈ maximalIdeal R) :
    LinearIndependent (ResidueField R) (fun i => (maximalIdeal R).toCotangent ⟨x i, hx i⟩) ↔
      IsCotangentLinearIndependent x := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h
    refine ⟨hx, fun r hr i => ?_⟩
    have := h (fun i => residue R (r i))
      (by rw [sum_residue_smul_toCotangent]; exact (Ideal.toCotangent_eq_zero _ _).mpr hr)
    exact (residue_eq_zero_iff _).mp (this i)
  · rintro ⟨-, h⟩ g hg i
    choose r hr using fun i => residue_surjective (R := R) (g i)
    have hg' : ∑ i, residue R (r i) • (maximalIdeal R).toCotangent ⟨x i, hx i⟩ = 0 := by
      simp_rw [hr]; exact hg
    rw [sum_residue_smul_toCotangent, Ideal.toCotangent_eq_zero] at hg'
    rw [← hr i]
    exact (residue_eq_zero_iff _).mpr (h r hg' i)

theorem mem_maximalIdeal_iff_map_mem_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) (b : B) :
    b ∈ maximalIdeal B ↔ φ b ∈ maximalIdeal C := by
  have := IsLocalHom.of_surjective φ hφ
  rw [← Ideal.mem_comap, maximalIdeal_comap]

theorem map_maximalIdeal_sq_of_surjective {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) :
    (maximalIdeal B ^ 2).map φ = maximalIdeal C ^ 2 := by
  rw [Ideal.map_pow, map_maximalIdeal_of_surjective φ hφ]

theorem isCotangentLinearIndependent_map_of_ker_eq_span {B C : Type*} [CommRing B] [CommRing C] [IsLocalRing B] [IsLocalRing C]
    (φ : B →+* C) (hφ : Function.Surjective φ) {c k : ℕ} (a : Fin c → B) (x : Fin k → B)
    (hker : RingHom.ker φ = Ideal.span (Set.range a)) (h : IsCotangentLinearIndependent (Fin.append a x)) :
    IsCotangentLinearIndependent (fun i => φ (x i)) := by
  have hxm : ∀ i, x i ∈ maximalIdeal B := fun i => by simpa using h.1 (Fin.natAdd c i)
  refine ⟨fun i => (mem_maximalIdeal_iff_map_mem_of_surjective φ hφ _).mp (hxm i), fun r hr => ?_⟩
  choose r' hr' using fun i => hφ (r i)
  have h2 : φ (∑ i, r' i * x i) ∈ (maximalIdeal B ^ 2).map φ := by
    rw [map_maximalIdeal_sq_of_surjective φ hφ]; simpa [map_sum, map_mul, hr'] using hr
  obtain ⟨w, hw, hw'⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).mp h2
  have h3 : ∑ i, r' i * x i - w ∈ Ideal.span (Set.range a) := by
    rw [← hker, RingHom.mem_ker, map_sub, hw', sub_self]
  obtain ⟨ra, hra⟩ := Ideal.mem_span_range_iff_exists_fun.mp h3
  have h4 := h.2 (Fin.append (fun j => - ra j) r') (by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have : ∑ j, -ra j * a j + ∑ i, r' i * x i = w := by
      simp only [neg_mul, Finset.sum_neg_distrib, hra]; ring
    rw [this]; exact hw)
  intro i
  rw [← hr' i]
  exact (mem_maximalIdeal_iff_map_mem_of_surjective φ hφ _).mp (by simpa using h4 (Fin.natAdd c i))

theorem exists_isRegularParameterSystem_append {R : Type*} [CommRing R] [IsRegularLocalRing R] {k : ℕ} (x : Fin k → R)
    (h : IsCotangentLinearIndependent x) : ∃ (l : ℕ) (y : Fin l → R),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R (k + l) (Fin.append x y) := by
  classical
  set toC := (maximalIdeal R).toCotangent
  let gx : Fin k → maximalIdeal R := fun i => ⟨x i, h.1 i⟩
  have hv : LinearIndependent (ResidueField R) (fun i => toC (gx i)) := (linearIndependent_toCotangent_iff x h.1).mpr h
  set W : Submodule (ResidueField R) (CotangentSpace R) := Submodule.span (ResidueField R) (Set.range fun i => toC (gx i))
  set l := Module.finrank (ResidueField R) (CotangentSpace R ⧸ W)
  let b := Module.finBasis (ResidueField R) (CotangentSpace R ⧸ W)
  have hsurj : ∀ q : CotangentSpace R ⧸ W, ∃ u : maximalIdeal R, W.mkQ (toC u) = q := fun q => by
    obtain ⟨v, rfl⟩ := W.mkQ_surjective q
    obtain ⟨u, rfl⟩ := Ideal.toCotangent_surjective _ v
    exact ⟨u, rfl⟩
  choose w hw using fun j => hsurj (b j)
  let g : Fin (k + l) → maximalIdeal R := Fin.append gx w
  have hdim : ((k + l : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance]
    have h1 := Submodule.finrank_quotient_add_finrank W
    have h2 : Module.finrank (ResidueField R) W = k := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    congr 2
    omega
  refine ⟨l, fun j => (w j : R), ?_, hdim⟩
  have hgv : (Fin.append x (fun j => (w j : R))) = fun i => (g i : R) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]; show x j = ((Fin.append gx w (Fin.castAdd l j) : maximalIdeal R) : R); rw [Fin.append_left]
    · simp only [Fin.append_right]; show (w j : R) = ((Fin.append gx w (Fin.natAdd k j) : maximalIdeal R) : R); rw [Fin.append_right]
  rw [hgv]
  have hspan : Submodule.span (ResidueField R) (toC '' Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    set S := Submodule.span (ResidueField R) (toC '' Set.range g)
    have hWS : W ≤ S := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨g (Fin.castAdd l i), ⟨_, rfl⟩, by simp [g]⟩)
    have hwS : ∀ j, toC (w j) ∈ S := fun j =>
      Submodule.subset_span ⟨g (Fin.natAdd k j), ⟨_, rfl⟩, by simp [g]⟩
    have hu := b.sum_repr (W.mkQ u)
    have hmem : u - ∑ j, (b.repr (W.mkQ u) j) • toC (w j) ∈ W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change W.mkQ (u - ∑ j, (b.repr (W.mkQ u) j) • toC (w j)) = 0
      rw [map_sub, map_sum]
      simp_rw [map_smul, hw]
      rw [hu, sub_self]
    have := S.add_mem (hWS hmem) (S.sum_mem (t := Finset.univ) fun j _ => S.smul_mem (b.repr (W.mkQ u) j) (hwS j))
    simpa using this
  rw [CotangentSpace.span_image_eq_top_iff] at hspan
  have := congrArg (Submodule.map (maximalIdeal R).subtype) hspan
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence
