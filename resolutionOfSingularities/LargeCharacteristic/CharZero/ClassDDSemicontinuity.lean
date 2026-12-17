import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.SemicontinuityFacts
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.MonicSystemCompletion

noncomputable section

universe u

open IsLocalRing
open scoped ENNReal

namespace LargeCharacteristic.CharZero

section SemicontinuityProofs

open LocalInvariant MvPowerSeries

section Helpers

private theorem classDDSemicontinuity_isLocalHom {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] {ι : A →+* B} (hι : IsLocalCompletion ι) : IsLocalHom ι := by
  have h := hι.comap_pow 1
  simp only [pow_one] at h
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hmem : a ∈ (maximalIdeal B).comap ι := by
    rw [h]
    exact hna
  exact (IsLocalRing.mem_maximalIdeal _).mp hmem ha

private theorem classDDSemicontinuity_residue_surj {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] {ι : A →+* B} (hι : IsLocalCompletion ι) (z : ResidueField B) :
    ∃ a : A, residue B (ι a) = z := by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, ha⟩ := hι.surjective_mod_pow 1 (Ideal.Quotient.mk _ b)
  refine ⟨a, ?_⟩
  have h1 : ι a - b ∈ maximalIdeal B := by
    simpa using Ideal.Quotient.eq.mp ha
  exact Ideal.Quotient.eq.mpr h1

private theorem classDDSemicontinuity_map_isLocalHom {σ k κ : Type*} [Field k] [Field κ]
    (j : k →+* κ) : IsLocalHom (MvPowerSeries.map (σ := σ) j) := by
  refine ⟨fun a ha => ?_⟩
  rw [MvPowerSeries.isUnit_iff_constantCoeff] at ha ⊢
  rw [MvPowerSeries.constantCoeff_map] at ha
  exact isUnit_iff_ne_zero.mpr ((map_ne_zero j).mp (isUnit_iff_ne_zero.mp ha))

private theorem classDDSemicontinuity_map_comp_symm {σ k κ : Type*} [Field k] [Field κ]
    (e : k ≃+* κ) :
    (MvPowerSeries.map (σ := σ) (e.symm : κ →+* k)).comp (MvPowerSeries.map (e : k →+* κ)) =
      RingHom.id _ := by
  ext a d
  simp

variable {D D₂ : Type u} [CommRing D] [IsLocalRing D] [CommRing D₂] [IsLocalRing D₂]

private theorem classDDSemicontinuity_torsionFree (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) :
    IsTorsionFreeVia D φ := by
  obtain ⟨n₀, φ₀, hφ₀, htf₀⟩ := hD.exists_projection
  haveI := hD.isNoetherianRing
  exact unmixed_isTorsionFreeVia hφ₀ htf₀ hφ

private theorem classDDSemicontinuity_root (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {r : ℕ}
    {x : Fin r → D} {f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D)) (Fin r)}
    (hf : IsCharacteristicSystem D φ x f) (i : Fin r) : Polynomial.eval₂ φ (x i) (f.f i) = 0 := by
  letI := φ.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.finite
  have htf := classDDSemicontinuity_torsionFree hD hφ
  have h := aeval_eq_zero_of_torsionFree (R := MvPowerSeries (Fin n) (ResidueField D)) (E := D)
    (fun v d hvd => htf v d hvd) (x i) (f.f i) (by
      rw [hf.map_eq i]
      unfold projectionCharpoly
      exact dif_pos this)
  rwa [Polynomial.aeval_def] at h

private theorem classDDSemicontinuity_facts {κ : Type*} [Field κ] [CharZero κ] {m : ℕ}
    (β : MvPowerSeries (Fin m) κ →+* D₂) (hfin : β.Finite) :
    IsNoetherianRing D₂ ∧ CharZero (ResidueField D₂) := by
  letI := β.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin m) κ) D₂ := hfin
  refine ⟨IsNoetherianRing.of_finite (MvPowerSeries (Fin m) κ) D₂, ?_⟩
  exact charZero_of_injective_ringHom ((residue D₂).comp (β.comp MvPowerSeries.C)).injective

private theorem classDDSemicontinuity_infinite (hD : IsClassDD D) (y : Ideal D) [y.IsPrime]
    (ι : Localization.AtPrime y →+* D₂) {n : ℕ}
    (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D) : Infinite (ResidueField D₂) := by
  haveI := hD.infinite_residueField
  exact Infinite.of_injective _
    ((residue D₂).comp ((ι.comp (algebraMap D _)).comp (φ.comp MvPowerSeries.C))).injective

end Helpers

section Projection

variable {D D₂ : Type u} [CommRing D] [IsLocalRing D] [CommRing D₂] [IsLocalRing D₂]
  [CharZero (ResidueField D)]

private theorem classDDSemicontinuity_isClassDD_mu_le (hD : IsClassDD D) (y : Ideal D) [y.IsPrime]
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.mu D₂ ≤ ClassDD.mu D := by
  obtain ⟨n, φ, hφ, hrank⟩ := ClassDD.exists_projectionRank_eq_mu hD
  obtain ⟨κ, _, _, m, θ, hθ, hflat, -⟩ := semicontinuityFacts_primeCompletion (y.comap φ)
  obtain ⟨β, -, hβloc, -, hβfin, hβtf, hβrank, -⟩ := primeFactor_exists.{u, 0} hD hφ y hι hθ hflat
  obtain ⟨hnoeth, hrchar⟩ := classDDSemicontinuity_facts β hβfin
  haveI := hnoeth
  haveI := hrchar
  haveI := hι.isAdicComplete
  haveI := hβloc
  obtain ⟨φ₃, hφ₃, htf₃, -, hfinres, hdeg⟩ := semicontinuityFacts_rankResidueDegree β hβfin hβtf
  have hDD : IsClassDD D₂ :=
    ⟨hnoeth, hι.isAdicComplete, classDDSemicontinuity_infinite hD y ι φ, ⟨m, φ₃, hφ₃, htf₃⟩⟩
  refine ⟨hDD, ?_⟩
  letI : Algebra κ (ResidueField D₂) := ((residue D₂).comp (β.comp MvPowerSeries.C)).toAlgebra
  haveI := hfinres
  have hpos : 0 < Module.finrank κ (ResidueField D₂) := Module.finrank_pos
  calc ClassDD.mu D₂ ≤ projectionRank D₂ φ₃ := ClassDD.mu_le hφ₃
    _ ≤ projectionRank D₂ φ₃ * Module.finrank κ (ResidueField D₂) := Nat.le_mul_of_pos_right _ hpos
    _ = _ := hdeg
    _ ≤ projectionRank D φ := hβrank
    _ = ClassDD.mu D := hrank

private theorem classDDSemicontinuity_residue_surj_of (y : Ideal D) [y.IsPrime]
    {ι : Localization.AtPrime y →+* D₂}
    (hι : IsLocalCompletion ι) {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}
    {κ : Type u} [Field κ] {m : ℕ}
    {θ : MvPowerSeries (Fin n) (ResidueField D) →+* MvPowerSeries (Fin m) κ}
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal (Fin m) κ) (y.comap φ) θ)
    {β : MvPowerSeries (Fin m) κ →+* D₂} [IsLocalHom β]
    (hβθ : β.comp θ = (ι.comp (algebraMap D (Localization.AtPrime y))).comp φ)
    (hsurj : ∀ d : D, ∃ v, d - φ v ∈ y) :
    Function.Surjective ((residue D₂).comp (β.comp MvPowerSeries.C)) := by
  haveI := classDDSemicontinuity_isLocalHom hι
  have hres : ∀ g : MvPowerSeries (Fin m) κ,
      residue D₂ (β g) = residue D₂ (β (MvPowerSeries.C (MvPowerSeries.constantCoeff g))) := by
    intro g
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply map_nonunit β
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal, map_sub, MvPowerSeries.constantCoeff_C,
      sub_self]
  have hD' : ∀ d : D, ∃ c : κ, residue D₂ (ι (algebraMap D _ d)) =
      residue D₂ (β (MvPowerSeries.C c)) ∧ (d ∉ y → c ≠ 0) := by
    intro d
    obtain ⟨v, hv⟩ := hsurj d
    refine ⟨MvPowerSeries.constantCoeff (θ v), ?_, fun hd hc => ?_⟩
    · rw [← hres]
      have h1 : ι (algebraMap D _ d) - β (θ v) ∈ maximalIdeal D₂ := by
        have h2 : β (θ v) = ι (algebraMap D _ (φ v)) := by
          rw [← RingHom.comp_apply β θ, hβθ]
          rfl
        rw [h2, ← map_sub, ← map_sub]
        apply map_nonunit ι
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        exact Ideal.mem_map_of_mem _ hv
      exact Ideal.Quotient.eq.mpr h1
    · apply hd
      have hθv : θ v ∈ seriesMaximalIdeal (Fin m) κ := mem_seriesMaximalIdeal.mpr hc
      have hvq : v ∈ y.comap φ := by
        rw [← hθ.1]
        exact hθv
      have h5 := y.add_mem hv (Ideal.mem_comap.mp hvq)
      rwa [sub_add_cancel] at h5
  intro z
  obtain ⟨a, rfl⟩ := classDDSemicontinuity_residue_surj hι z
  obtain ⟨⟨d, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl a
  obtain ⟨c₁, hc₁, -⟩ := hD' d
  obtain ⟨c₂, hc₂, hc₂0⟩ := hD' s
  have hs0 : c₂ ≠ 0 := hc₂0 s.2
  refine ⟨c₁ / c₂, ?_⟩
  have hmk : IsLocalization.mk' (Localization.AtPrime y) d s * algebraMap D _ (s : D) =
      algebraMap D _ d := IsLocalization.mk'_spec _ d s
  have h3 : residue D₂ (ι (IsLocalization.mk' (Localization.AtPrime y) d s)) *
      residue D₂ (ι (algebraMap D _ (s : D))) = residue D₂ (ι (algebraMap D _ d)) := by
    rw [← map_mul, ← map_mul, hmk]
  rw [hc₁, hc₂] at h3
  have h4 : residue D₂ (β (MvPowerSeries.C c₂)) ≠ 0 := by
    exact (map_ne_zero ((residue D₂).comp (β.comp MvPowerSeries.C))).mpr hs0
  simp only [RingHom.comp_apply, map_div₀]
  rw [← h3, mul_div_assoc, div_self h4, mul_one]

private theorem classDDSemicontinuity_projection (hD : IsClassDD D)
    {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (y : Ideal D) [y.IsPrime] {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    {r : ℕ} {x : Fin r → D} (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D)) (Fin r)}
    (hf : IsCharacteristicSystem D φ x f)
    (hcase : projectionRank D φ ≤ ClassDD.mu D₂ ∨
      ((∀ y' : Ideal D, y'.IsPrime → y'.comap φ = y.comap φ → y' = y) ∧ ∀ d : D, ∃ v, d - φ v ∈ y)) :
    ∃ (m : ℕ)
      (θ₂ : MvPowerSeries (Fin n) (ResidueField D) →+* MvPowerSeries (Fin m) (ResidueField D₂))
      (φ₂ : MvPowerSeries (Fin m) (ResidueField D₂) →+* D₂),
      MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal (Fin m) (ResidueField D₂)) (y.comap φ) θ₂ ∧
      (m : WithBot ℕ∞) + ringKrullDim (MvPowerSeries (Fin n) (ResidueField D) ⧸ y.comap φ) = n ∧
      φ₂.comp θ₂ = (ι.comp (algebraMap D (Localization.AtPrime y))).comp φ ∧
      IsProjection D₂ φ₂ ∧ projectionRank D₂ φ₂ = projectionRank D φ ∧
      Function.Surjective (MvPolynomial.eval₂Hom φ₂ fun i => ι (algebraMap D _ (x i))) ∧
      IsCharacteristicSystem D₂ φ₂ (fun i => ι (algebraMap D _ (x i))) (f.map θ₂) ∧
      IsClassDD D₂ ∧ CharZero (ResidueField D₂) := by
  obtain ⟨κ, _, _, m, θ, hθ, hflat, hdimq⟩ := semicontinuityFacts_primeCompletion (y.comap φ)
  obtain ⟨β, hβθ, hβloc, -, hβfin, hβtf, hβrank, -, -, -⟩ :=
    primeFactor_exists.{u, 0} hD hφ y hι hθ hflat
  obtain ⟨hnoeth, hrchar⟩ := classDDSemicontinuity_facts β hβfin
  haveI := hnoeth
  haveI := hrchar
  haveI := hι.isAdicComplete
  haveI := hβloc
  obtain ⟨φ₃, hφ₃, htf₃, -, hfinres, hdeg⟩ := semicontinuityFacts_rankResidueDegree β hβfin hβtf
  have hDD : IsClassDD D₂ :=
    ⟨hnoeth, hι.isAdicComplete, classDDSemicontinuity_infinite hD y ι φ, ⟨m, φ₃, hφ₃, htf₃⟩⟩
  have hbij : Function.Bijective ((residue D₂).comp (β.comp MvPowerSeries.C)) := by
    refine ⟨RingHom.injective _, ?_⟩
    rcases hcase with hle | ⟨-, hsurj⟩
    · letI : Algebra κ (ResidueField D₂) := ((residue D₂).comp (β.comp MvPowerSeries.C)).toAlgebra
      haveI := hfinres
      have hpos : 0 < Module.finrank κ (ResidueField D₂) := Module.finrank_pos
      have hmu := ClassDD.mu_le hφ₃
      have hfpos : 0 < projectionRank D φ := hf.deg_eq ▸ f.deg_pos
      have ha : 0 < projectionRank D₂ φ₃ := lt_of_lt_of_le hfpos (hle.trans hmu)
      have h2 : projectionRank D₂ φ₃ * Module.finrank κ (ResidueField D₂) ≤
          projectionRank D₂ φ₃ * 1 := by
        rw [mul_one, hdeg]
        exact (hβrank.trans hle).trans hmu
      have h3 := Nat.le_of_mul_le_mul_left h2 ha
      have h1 : Module.finrank κ (ResidueField D₂) = 1 := by omega
      have htop := Subalgebra.bot_eq_top_of_finrank_eq_one h1
      intro z
      have hz : z ∈ (⊥ : Subalgebra κ (ResidueField D₂)) := by
        rw [htop]
        trivial
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hz
      exact ⟨c, hc⟩
    · exact classDDSemicontinuity_residue_surj_of y hι hθ hβθ hsurj
  let e : κ ≃+* ResidueField D₂ := RingEquiv.ofBijective _ hbij
  obtain ⟨hθ₂, hflat₂⟩ := isCompletionAtPrime_map_ringEquiv hθ e
  obtain ⟨θ₂, hθ₂eq⟩ : ∃ θ₂, θ₂ = (MvPowerSeries.map (e : κ →+* ResidueField D₂)).comp θ :=
    ⟨_, rfl⟩
  rw [← hθ₂eq] at hθ₂ hflat₂
  obtain ⟨β₂, hβ₂θ, hβ₂loc, hβ₂inj, hβ₂fin, -, hβ₂rank, hβ₂gen, hβ₂char, hβ₂uniq⟩ :=
    primeFactor_exists.{u, 0} hD hφ y hι hθ₂ (hflat₂ hflat)
  haveI := hβ₂loc
  haveI := classDDSemicontinuity_map_isLocalHom (σ := Fin m) (e.symm : ResidueField D₂ →+* κ)
  have h1 : (MvPowerSeries.map (e.symm : ResidueField D₂ →+* κ)).comp θ₂ = θ := by
    rw [hθ₂eq, ← RingHom.comp_assoc, classDDSemicontinuity_map_comp_symm, RingHom.id_comp]
  have hext : β₂ = β.comp (MvPowerSeries.map (e.symm : ResidueField D₂ →+* κ)) := by
    apply primeCompletion_hom_ext hθ₂
    rw [RingHom.comp_assoc, h1, hβ₂θ, hβθ]
  have hres₂ : ∀ c, residue D₂ (β₂ (MvPowerSeries.C c)) = c := by
    intro c
    rw [hext, RingHom.comp_apply, MvPowerSeries.map_C]
    exact e.apply_symm_apply c
  have hφ₂ : IsProjection D₂ β₂ := ⟨hβ₂inj, hβ₂loc, hres₂, hβ₂fin⟩
  have hrank₂ : projectionRank D₂ β₂ = projectionRank D φ := by
    rcases hcase with hle | ⟨huniq, -⟩
    · exact le_antisymm hβ₂rank (hle.trans (ClassDD.mu_le hφ₂))
    · exact hβ₂uniq huniq
  refine ⟨m, θ₂, β₂, hθ₂, hdimq, hβ₂θ, hφ₂, hrank₂, hβ₂gen x hx, ⟨?_, fun i => ?_⟩, hDD, hrchar⟩
  · rw [MonicSystem.map_deg, hrank₂, hf.deg_eq]
  · rw [MonicSystem.map_f]
    unfold projectionCharpoly
    letI := β₂.toAlgebra
    haveI : Module.Finite (MvPowerSeries (Fin m) (ResidueField D₂)) D₂ := hβ₂fin
    rw [dif_pos this]
    exact hβ₂char hrank₂ (x i) (f.f i) (hf.map_eq i)

end Projection

section Generic

private theorem classDDSemicontinuity_ringKrullDim_eq {E : Type*} [CommRing E] [IsLocalRing E] {m : ℕ}
    {φ₂ : MvPowerSeries (Fin m) (ResidueField E) →+* E} (hφ₂ : IsProjection E φ₂) :
    ringKrullDim E = m := by
  letI := φ₂.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin m) (ResidueField E)) E := hφ₂.finite
  rw [← ringKrullDim_eq_of_isIntegral (A := MvPowerSeries (Fin m) (ResidueField E)) (B := E)
    hφ₂.injective, ringKrullDim_mvPowerSeries]
  simp

private theorem classDDSemicontinuity_le_of_add_eq {V : Type*} [CommRing V] (q : Ideal V) [q.IsPrime]
    {m n : ℕ} (h : (m : WithBot ℕ∞) + ringKrullDim (V ⧸ q) = n) : m ≤ n := by
  have h0 : 0 ≤ ringKrullDim (V ⧸ q) := ringKrullDim_nonneg_of_nontrivial
  have h1 : (m : WithBot ℕ∞) ≤ n := by
    calc (m : WithBot ℕ∞) = m + 0 := (add_zero _).symm
      _ ≤ m + ringKrullDim (V ⧸ q) := add_le_add le_rfl h0
      _ = n := h
  exact_mod_cast h1

private theorem classDDSemicontinuity_ideal_map {D D₂ V V₂ : Type*} [CommRing D] [CommRing D₂]
    [CommRing V] [CommRing V₂] {r : ℕ} (φ : V →+* D)
    (ιD : D →+* D₂) (θ₂ : V →+* V₂) (φ₂ : V₂ →+* D₂) (hcomp : φ₂.comp θ₂ = ιD.comp φ)
    (x : Fin r → D) (c : Fin r → V) (I : Ideal V) :
    Ideal.span (Set.range fun i => ιD (x i) - φ₂ (θ₂ (c i))) ⊔ (I.map θ₂).map φ₂ =
      (Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ I.map φ).map ιD := by
  have h : ∀ v, φ₂ (θ₂ v) = ιD (φ v) := fun v => by
    rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply]
  have hfun : (fun i => ιD (x i) - φ₂ (θ₂ (c i))) = ιD ∘ fun i => x i - φ (c i) := by
    funext i
    simp [h]
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_map, hcomp, hfun, Set.range_comp]

private theorem classDDSemicontinuity_unique {D V : Type*} [CommRing D] [CommRing V] (φ : V →+* D)
    {r : ℕ} {x : Fin r → D}
    (hx : Function.Surjective (MvPolynomial.eval₂Hom φ x)) (c : Fin r → V) (y : Ideal D)
    [y.IsPrime] (hxy : Ideal.span (Set.range fun i => x i - φ (c i)) ≤ y)
    (hall : ∀ y' : Ideal D, y'.IsPrime → y'.comap φ = y.comap φ →
      Ideal.span (Set.range fun i => x i - φ (c i)) ≤ y') :
    (∀ y' : Ideal D, y'.IsPrime → y'.comap φ = y.comap φ → y' = y) ∧
      ∀ d : D, ∃ v, d - φ v ∈ y := by
  refine ⟨fun y' hy' hc => ?_, fun d => ?_⟩
  · have hxy' := hall y' hy' hc
    ext d
    obtain ⟨v, hv⟩ := exists_sub_mem_span_sub φ x hx c d
    constructor
    · intro hd
      have h1 : φ v ∈ y' := by
        have := y'.sub_mem hd (hxy' hv)
        rwa [sub_sub_cancel] at this
      have h2 : φ v ∈ y := by
        have : v ∈ y'.comap φ := h1
        rw [hc] at this
        exact this
      have := y.add_mem (hxy hv) h2
      rwa [sub_add_cancel] at this
    · intro hd
      have h1 : φ v ∈ y := by
        have := y.sub_mem hd (hxy hv)
        rwa [sub_sub_cancel] at this
      have h2 : φ v ∈ y' := by
        have : v ∈ y.comap φ := h1
        rw [← hc] at this
        exact this
      have := y'.add_mem (hxy' hv) h2
      rwa [sub_add_cancel] at this
  · obtain ⟨v, hv⟩ := exists_sub_mem_span_sub φ x hx c d
    exact ⟨v, hxy hv⟩

private theorem classDDSemicontinuity_withBot_cancel {m k n : ℕ} {d : WithBot ℕ∞}
    (h1 : (m : WithBot ℕ∞) + d = n) (h2 : d + k = n) : m = k := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h1
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h3 : (((m : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) := by
        rw [WithBot.coe_add]
        exact h1
      rw [add_top] at h3
      exact ENat.top_ne_natCast n (WithBot.coe_injective h3)
    | coe d' =>
      have h1' : m + d' = n := by exact_mod_cast h1
      have h2' : d' + k = n := by exact_mod_cast h2
      omega

private theorem classDDSemicontinuity_inv_map_le {σ τ k κ ι : Type*} [Fintype σ] [Fintype τ] [Field k]
    [Field κ] {N : ℕ} (g : Gauge N) (F : MonicSystem (MvPowerSeries σ k) ι)
    (β : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (h : ∀ c C, F.Admissible c C → ∃ C' : Centre τ κ,
      (F.map β).Admissible (fun i => β (c i)) C' ∧ g.psi C'.w = g.psi C.w) :
    (F.map β).inv g ≤ F.inv g := by
  show (F.map β).inv g ≤ ⨅ (c : ι → MvPowerSeries σ k) (C : Centre σ k) (_ : F.Admissible c C),
    ENNReal.ofReal (g.psi C.w)
  refine le_iInf₂ fun c C => le_iInf fun hC => ?_
  obtain ⟨C', h1, h2⟩ := h c C hC
  rw [← h2]
  exact MonicSystem.inv_le _ g h1

end Generic

section Comparison

variable {D D₂ : Type u} [CommRing D] [IsLocalRing D] [CommRing D₂] [IsLocalRing D₂]
  [CharZero (ResidueField D)] {N : ℕ} [NeZero N]

private theorem classDDSemicontinuity_inv_of_mu_eq (hD : IsClassDD D) (g : Gauge N) (hg : GoodLarge g)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : ringKrullDim (D ⧸ y) = 1)
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    (hmu : ClassDD.mu D₂ = ClassDD.mu D) :
    ClassDD.inv D g ≤ ClassDD.inv D₂ g ∧
      (ClassDD.inv D₂ g = ClassDD.inv D g ↔ ClassDD.pStar D g ≤ y) ∧
      (ClassDD.inv D₂ g = ClassDD.inv D g →
        (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
          (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
        ClassDD.pStar D₂ g =
          (ClassDD.pStar D g).map (ι.comp (algebraMap D (Localization.AtPrime y)))) := by
  obtain ⟨n, φ, r, x, f, c, C, hφ, hx, hf, hJ⟩ := CharZero.ClassDD.exists_optimal hD g hg hdim
  have hrank : projectionRank D φ = ClassDD.mu D := ClassDD.projectionRank_eq_mu hD hφ
  obtain ⟨m, θ₂, φ₂, hθ₂, hdimq, hcomp, hφ₂, hrank₂, hx₂, hf₂, hDD, hrchar⟩ :=
    classDDSemicontinuity_projection hD hφ.isProjection y hι hx hf (Or.inl (by rw [hrank, hmu]))
  haveI := hrchar
  have hq1 : ringKrullDim (MvPowerSeries (Fin n) (ResidueField D) ⧸ y.comap φ) = 1 := by
    rw [ringKrullDim_quotient_comap φ hφ.isProjection.finite y, hy]
  have hn : Fintype.card (Fin n) < N := card_lt_of_isProjection hD hφ.isProjection hdim
  have hσ₁ : Fintype.card (Fin n) + 1 ≤ N := hn
  have hφ₂red : IsReductionProjection D₂ φ₂ :=
    ClassDD.isReductionProjection_of_projectionRank_eq_mu hDD hφ₂ (by rw [hrank₂, hrank, hmu])
  have hdim₂ : ringKrullDim D₂ < N := by
    rw [classDDSemicontinuity_ringKrullDim_eq hφ₂]
    have h1 := classDDSemicontinuity_le_of_add_eq (y.comap φ) hdimq
    have h2 : n < N := by simpa using hn
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hinv : ClassDD.inv D g = f.inv g := CharZero.ClassDD.inv_eq_inv hD g hg hdim hφ hx hf
  have hinv₂ : ClassDD.inv D₂ g = (f.map θ₂).inv g :=
    CharZero.ClassDD.inv_eq_inv hDD g hg hdim₂ hφ₂red hx₂ hf₂
  obtain ⟨hiff, hopt⟩ := CharZero.MonicSystem.IsOptimal.inv_map_completion_eq_iff f g hg hσ₁
    (y.comap φ) hq1 θ₂ hθ₂ hJ
  have hle := CharZero.MonicSystem.sc1_inv_le f g hg hσ₁ (y.comap φ) hq1 θ₂ hθ₂
  have hP : ClassDD.pStar D g =
      Ideal.span (Set.range fun i => x i - φ (c i)) ⊔ C.plusIdeal.map φ :=
    CharZero.ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ
  have hPy : ClassDD.pStar D g ≤ y ↔ C.plusIdeal ≤ y.comap φ := by
    rw [hP]
    constructor
    · intro h
      exact Ideal.map_le_iff_le_comap.mp (le_sup_right.trans h)
    · intro h
      have h2 : C.plusIdeal.map φ ≤ y := Ideal.map_le_iff_le_comap.mpr h
      refine sup_le ?_ h2
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact admissible_sub_mem_of_plusIdeal_le φ x f
        (classDDSemicontinuity_root hD hφ.isProjection hf) hJ.1 y h2 i
  refine ⟨by rw [hinv, hinv₂]; exact hle, by rw [hinv, hinv₂, hPy]; exact hiff, fun heq => ?_⟩
  have hplus : C.plusIdeal ≤ y.comap φ := hiff.mp (by rw [← hinv, ← hinv₂]; exact heq)
  obtain ⟨v₂, hopt₂, hideal⟩ := hopt hplus
  refine ⟨fun a ha ha1 => ?_, ?_⟩
  · rw [CharZero.ClassDD.dIdeal_eq hDD g hg hdim₂ hφ₂red hx₂ hf₂ hopt₂ ha ha1,
      CharZero.ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ ha ha1, hideal a]
    exact classDDSemicontinuity_ideal_map φ (ι.comp (algebraMap D _)) θ₂ φ₂ hcomp x c (C.ideal a)
  · rw [CharZero.ClassDD.pStar_eq hDD g hg hdim₂ hφ₂red hx₂ hf₂ hopt₂, hP,
      plusIdeal_eq_map C v₂ θ₂ hideal]
    exact classDDSemicontinuity_ideal_map φ (ι.comp (algebraMap D _)) θ₂ φ₂ hcomp x c C.plusIdeal

private theorem classDDSemicontinuity_mu_eq_of_le (hD : IsClassDD D) (g : Gauge N) (hg : GoodLarge g)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : ringKrullDim (D ⧸ y) = 1)
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    (hle : ClassDD.pStar D g ≤ y) : ClassDD.mu D₂ = ClassDD.mu D := by
  obtain ⟨n, φ, r, x, f, c, C, hφ, hx, hf, hJ⟩ := CharZero.ClassDD.exists_optimal hD g hg hdim
  have hrank : projectionRank D φ = ClassDD.mu D := ClassDD.projectionRank_eq_mu hD hφ
  rw [CharZero.ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ] at hle
  have hroot := classDDSemicontinuity_root hD hφ.isProjection hf
  have hplus : C.plusIdeal.map φ ≤ y := le_sup_right.trans hle
  have hxc : Ideal.span (Set.range fun i => x i - φ (c i)) ≤ y := le_sup_left.trans hle
  have hall : ∀ y' : Ideal D, y'.IsPrime → y'.comap φ = y.comap φ →
      Ideal.span (Set.range fun i => x i - φ (c i)) ≤ y' := by
    intro y' hy' hc
    haveI := hy'
    have h2 : C.plusIdeal.map φ ≤ y' := by
      rw [Ideal.map_le_iff_le_comap, hc, ← Ideal.map_le_iff_le_comap]
      exact hplus
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact admissible_sub_mem_of_plusIdeal_le φ x f hroot hJ.1 y' h2 i
  obtain ⟨huniq, hsurj⟩ := classDDSemicontinuity_unique φ hx c y hxc hall
  obtain ⟨m, θ₂, φ₂, hθ₂, -, -, hφ₂, hrank₂, hx₂, hf₂, hDD, hrchar⟩ :=
    classDDSemicontinuity_projection hD hφ.isProjection y hι hx hf (Or.inr ⟨huniq, hsurj⟩)
  haveI := hrchar
  have hq1 : ringKrullDim (MvPowerSeries (Fin n) (ResidueField D) ⧸ y.comap φ) = 1 := by
    rw [ringKrullDim_quotient_comap φ hφ.isProjection.finite y, hy]
  have hσ₁ : Fintype.card (Fin n) + 1 ≤ N := card_lt_of_isProjection hD hφ.isProjection hdim
  obtain ⟨v₂, had, -, -⟩ := f.sc1_admissible_of_plusIdeal_le g hσ₁ (y.comap φ) hq1 θ₂ hθ₂ hJ.1
    (Ideal.map_le_iff_le_comap.mp hplus)
  have hred := isReductionProjection_of_admissible hDD hφ₂ hx₂ hf₂ had
  rw [← ClassDD.projectionRank_eq_mu hDD hred, hrank₂, hrank]

private theorem classDDSemicontinuity_pStar (hD : IsClassDD D) (g : Gauge N) (hg : GoodLarge g)
    (hdim : ringKrullDim D < N) (y : Ideal D)
    [y.IsPrime] (hy : y = ClassDD.pStar D g) {ι : Localization.AtPrime y →+* D₂}
    (hι : IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.mu D₂ = ClassDD.mu D ∧ ClassDD.inv D₂ g = ClassDD.inv D g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
        (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
      ClassDD.pStar D₂ g = maximalIdeal D₂ := by
  classical
  obtain ⟨n, φ, r, x, f, c, C, hφ, hx, hf, hJ⟩ := CharZero.ClassDD.exists_optimal hD g hg hdim
  have hrank : projectionRank D φ = ClassDD.mu D := ClassDD.projectionRank_eq_mu hD hφ
  have htf := classDDSemicontinuity_torsionFree hD hφ.isProjection
  have hP := CharZero.ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ
  have hyP := hy.trans hP
  have hq : y.comap φ = C.plusIdeal := by
    rw [hyP]
    exact comap_sub_sup_plusIdeal hφ.isProjection htf hx hf hJ.1
  have hroot := classDDSemicontinuity_root hD hφ.isProjection hf
  have hplus : C.plusIdeal.map φ ≤ y := hyP ▸ le_sup_right
  have hxc : Ideal.span (Set.range fun i => x i - φ (c i)) ≤ y := hyP ▸ le_sup_left
  have hall : ∀ y' : Ideal D, y'.IsPrime → y'.comap φ = y.comap φ →
      Ideal.span (Set.range fun i => x i - φ (c i)) ≤ y' := by
    intro y' hy' hc
    haveI := hy'
    have h2 : C.plusIdeal.map φ ≤ y' := by
      rw [Ideal.map_le_iff_le_comap, hc, ← Ideal.map_le_iff_le_comap]
      exact hplus
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact admissible_sub_mem_of_plusIdeal_le φ x f hroot hJ.1 y' h2 i
  obtain ⟨huniq, hsurj⟩ := classDDSemicontinuity_unique φ hx c y hxc hall
  obtain ⟨m, θ₂, φ₂, hθ₂, hdimq, hcomp, hφ₂, hrank₂, hx₂, hf₂, hDD, hrchar⟩ :=
    classDDSemicontinuity_projection hD hφ.isProjection y hι hx hf (Or.inr ⟨huniq, hsurj⟩)
  haveI := hrchar
  haveI := hι.isAdicComplete
  rw [hq] at hθ₂ hdimq
  obtain ⟨hprime, hdimplus⟩ := plusIdeal_isPrime_ringKrullDim C
  haveI := hprime
  have hm : m = Nat.card C.plusIndices := by
    rw [Fintype.card_fin] at hdimplus
    exact classDDSemicontinuity_withBot_cancel hdimq hdimplus
  obtain ⟨v₂, had, hideal, hpsi⟩ := admissible_map_completion_plusIdeal f hJ.1 hθ₂ hm
  have hred := isReductionProjection_of_admissible hDD hφ₂ hx₂ hf₂ had
  have hmu : ClassDD.mu D₂ = ClassDD.mu D := by
    rw [← ClassDD.projectionRank_eq_mu hDD hred, hrank₂, hrank]
  have hn : Fintype.card (Fin n) < N := card_lt_of_isProjection hD hφ.isProjection hdim
  have hσ : Fintype.card (Fin n) ≤ N := hn.le
  have hσ₁ : Fintype.card (Fin n) + 1 ≤ N := hn
  have hdim₂ : ringKrullDim D₂ < N := by
    rw [classDDSemicontinuity_ringKrullDim_eq hφ₂]
    have h1 := classDDSemicontinuity_le_of_add_eq C.plusIdeal hdimq
    have h2 : n < N := by simpa using hn
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hinv : ClassDD.inv D g = f.inv g := CharZero.ClassDD.inv_eq_inv hD g hg hdim hφ hx hf
  have hinv₂ : ClassDD.inv D₂ g = (f.map θ₂).inv g :=
    CharZero.ClassDD.inv_eq_inv hDD g hg hdim₂ hred hx₂ hf₂
  have hle1 : (f.map θ₂).inv g ≤ f.inv g :=
    calc (f.map θ₂).inv g ≤ ENNReal.ofReal (g.psi v₂.w) := (f.map θ₂).inv_le g had
      _ ≤ ENNReal.ofReal (g.psi C.w) := ENNReal.ofReal_le_ofReal (hpsi g hσ)
      _ = f.inv g := hJ.2
  obtain ⟨K, _, _, χ, hχY, hχmem, hχinv⟩ := semicontinuityFacts_plusChain g hg C hσ₁
  obtain ⟨β', hβ'θ, hβ'loc⟩ := primeCompletion_lift hθ₂ χ
    (fun a ha => by rw [← seriesMaximalIdeal_eq]; exact (hχmem a).mp ha)
    (fun a ha => by
      by_contra h
      exact ha ((hχmem a).mpr (by
        rw [seriesMaximalIdeal_eq]; exact (IsLocalRing.mem_maximalIdeal _).mpr h)))
  haveI := hβ'loc
  have hcardm : Fintype.card (Fin m) = Fintype.card C.plusIndices := by
    rw [Fintype.card_fin, hm, Nat.card_eq_fintype_card]
  let e : Fin m ≃ C.plusIndices := Fintype.equivOfCardEq hcardm
  have hZ : Ideal.span (Set.range fun i => θ₂ (C.Y (e i))) =
      seriesMaximalIdeal (Fin m) (ResidueField D₂) := by
    rw [← primeCompletion_map_eq hθ₂, Centre.plusIdeal, Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨C.Y (e i), ⟨e i, (e i).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨e.symm ⟨s, hs⟩, by simp⟩
  have hβZ : ∀ i, β' (θ₂ (C.Y (e i))) = X (e i) := fun i => by
    rw [← RingHom.comp_apply, hβ'θ, hχY]
  have htr := classDDSemicontinuity_inv_map_le g (f.map θ₂) β' fun c' C' hC' => by
    obtain ⟨C'', h1, h2, -⟩ := admissible_map_of_map_eq_X (f.map θ₂) β' e _ hZ hβZ hC'
    refine ⟨C'', h1, ?_⟩
    rw [h2]
    exact LocalInvariant.psi_comp_equiv g e.symm C'.w
  have hmapmap : (f.map θ₂).map β' = f.map χ := by
    rw [MonicSystem.map_map, hβ'θ]
  rw [hmapmap] at htr
  have hge : f.inv g ≤ (f.map θ₂).inv g := (hχinv f).trans htr
  have heq : (f.map θ₂).inv g = f.inv g := le_antisymm hle1 hge
  have hopt₂ : (f.map θ₂).IsOptimal g (fun i => θ₂ (c i)) v₂ := by
    refine ⟨had, le_antisymm ?_ ((f.map θ₂).inv_le g had)⟩
    rw [heq, ← hJ.2]
    exact ENNReal.ofReal_le_ofReal (hpsi g hσ)
  refine ⟨hDD, hmu, by rw [hinv, hinv₂, heq], fun a ha ha1 => ?_, ?_⟩
  · rw [CharZero.ClassDD.dIdeal_eq hDD g hg hdim₂ hred hx₂ hf₂ hopt₂ ha ha1,
      CharZero.ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ ha ha1, hideal a]
    exact classDDSemicontinuity_ideal_map φ (ι.comp (algebraMap D _)) θ₂ φ₂ hcomp x c (C.ideal a)
  · haveI := classDDSemicontinuity_isLocalHom hι
    haveI := hφ₂.isLocalHom
    rw [CharZero.ClassDD.pStar_eq hDD g hg hdim₂ hred hx₂ hf₂ hopt₂, plusIdeal_eq_map C v₂ θ₂ hideal,
      primeCompletion_map_eq hθ₂]
    have hxy : ∀ i, ι (algebraMap D _ (x i)) - φ₂ (θ₂ (c i)) ∈ maximalIdeal D₂ := fun i => by
      have h1 : φ₂ (θ₂ (c i)) = ι (algebraMap D _ (φ (c i))) := by
        rw [← RingHom.comp_apply φ₂ θ₂, hcomp]
        rfl
      rw [h1, ← map_sub, ← map_sub]
      apply map_nonunit ι
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hxc (Ideal.subset_span ⟨i, rfl⟩))
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hxy i
      · rw [Ideal.map_le_iff_le_comap, seriesMaximalIdeal_eq]
        intro v hv
        exact map_nonunit φ₂ v hv
    · intro z hz
      obtain ⟨v, hv⟩ := exists_sub_mem_span_sub φ₂ _ hx₂ (fun i => θ₂ (c i)) z
      have hspan : Ideal.span (Set.range fun i => ι (algebraMap D _ (x i)) - φ₂ (θ₂ (c i))) ≤
          maximalIdeal D₂ := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact hxy i
      have hφv : φ₂ v ∈ maximalIdeal D₂ := by
        have := (maximalIdeal D₂).sub_mem hz (hspan hv)
        rwa [sub_sub_cancel] at this
      have hv' : v ∈ seriesMaximalIdeal (Fin m) (ResidueField D₂) := by
        rw [seriesMaximalIdeal_eq]
        by_contra hvn
        exact (IsLocalRing.mem_maximalIdeal _).mp hφv
          ((IsLocalRing.notMem_maximalIdeal.mp hvn).map φ₂)
      have := Ideal.add_mem _ (Ideal.mem_sup_left hv)
        (Ideal.mem_sup_right (Ideal.mem_map_of_mem φ₂ hv'))
      rwa [sub_add_cancel] at this

end Comparison

end SemicontinuityProofs

section Semicontinuity

variable {D D₂ : Type u} [CommRing D] [IsLocalRing D] [CommRing D₂] [IsLocalRing D₂]
  [CharZero (ResidueField D)] {N : ℕ} [NeZero N]

theorem ClassDD.sc1 (hD : IsClassDD D) (g : Gauge N) (hg : GoodLarge g) (hdim : ringKrullDim D < N)
    (y : Ideal D) [y.IsPrime] (hy : ringKrullDim (D ⧸ y) = 1)
    (hinf : Infinite (ResidueField (Localization.AtPrime y)))
    {ι : Localization.AtPrime y →+* D₂} (hι : LocalInvariant.IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.io D g ≤ ClassDD.io D₂ g ∧
      (ClassDD.io D₂ g = ClassDD.io D g ↔ ClassDD.pStar D g ≤ y) ∧
      (ClassDD.io D₂ g = ClassDD.io D g →
        (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
          (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
        ClassDD.pStar D₂ g =
          (ClassDD.pStar D g).map (ι.comp (algebraMap D (Localization.AtPrime y)))) := by
  obtain ⟨hD₂, hmu⟩ := classDDSemicontinuity_isClassDD_mu_le hD y hι
  rcases Nat.lt_or_eq_of_le hmu with hlt | heq
  · have hnot : ¬ ClassDD.pStar D g ≤ y := fun h => by
      have := classDDSemicontinuity_mu_eq_of_le hD g hg hdim y hy hι h
      omega
    have hne : ClassDD.io D₂ g ≠ ClassDD.io D g := fun h => by
      simp only [ClassDD.io, toLex_inj, Prod.mk.injEq, OrderDual.toDual_inj] at h
      omega
    refine ⟨hD₂, ?_, ⟨fun h => absurd h hne, fun h => absurd h hnot⟩, fun h => absurd h hne⟩
    unfold ClassDD.io
    rw [Prod.Lex.toLex_le_toLex]
    exact Or.inl (OrderDual.toDual_lt_toDual.mpr hlt)
  · obtain ⟨hle, hiff, himp⟩ := classDDSemicontinuity_inv_of_mu_eq hD g hg hdim y hy hι heq
    have hio : ClassDD.io D₂ g = ClassDD.io D g ↔ ClassDD.inv D₂ g = ClassDD.inv D g := by
      simp only [ClassDD.io, toLex_inj, Prod.mk.injEq, heq, true_and]
    refine ⟨hD₂, ?_, hio.trans hiff, fun h => himp (hio.mp h)⟩
    unfold ClassDD.io
    rw [Prod.Lex.toLex_le_toLex]
    exact Or.inr ⟨by rw [heq], hle⟩

theorem ClassDD.sc1_pStar (hD : IsClassDD D) (g : Gauge N) (hg : GoodLarge g)
    (hdim : ringKrullDim D < N) (y : Ideal D) [y.IsPrime] (hy : y = ClassDD.pStar D g)
    {ι : Localization.AtPrime y →+* D₂} (hι : LocalInvariant.IsLocalCompletion ι) :
    IsClassDD D₂ ∧ ClassDD.io D₂ g = ClassDD.io D g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a =
        (ClassDD.dIdeal D g a).map (ι.comp (algebraMap D (Localization.AtPrime y)))) ∧
      ClassDD.pStar D₂ g = maximalIdeal D₂ := by
  obtain ⟨hD₂, hmu, hinv, hd, hP⟩ := classDDSemicontinuity_pStar hD g hg hdim y hy hι
  refine ⟨hD₂, ?_, hd, hP⟩
  simp only [ClassDD.io, hmu, hinv]

end Semicontinuity

end LargeCharacteristic.CharZero

end
