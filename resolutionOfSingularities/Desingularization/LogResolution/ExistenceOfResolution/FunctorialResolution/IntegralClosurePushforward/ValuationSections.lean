import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.LocalMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IntegralClosureIdealComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ValuationSections
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.fromSpec_mem_basicOpen_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) (f : Γ(X, U)) : hU.fromSpec q ∈ X.basicOpen f ↔ f ∉ q.asIdeal := by
  show q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen f ↔ _
  rw [hU.fromSpec_preimage_basicOpen]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.fromSpec_mem_self {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    hU.fromSpec q ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨q, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.false_of_mem_support_basicOpen {W N : Scheme.{u}} (g : W ⟶ N) [QuasiCompact g] (L : N.IdealSheafData) {d : ℕ} (hd : 0 < d)
    (hsurj : Function.Surjective g) (V : N.affineOpens) {x : Γ(N, V.1)}
    (hx : x ∈ (((L.comap g) ^ d).map g).ideal V) (y : N) (hyV : y ∈ V.1) (hyx : y ∈ N.basicOpen x)
    (hyL : y ∈ L.support) : False := by
  obtain ⟨w, rfl⟩ := hsurj y
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, hUle⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show w ∈ g ⁻¹ᵁ V.1 from hyV) (g ⁻¹ᵁ V.1).2
  replace hUle : U ≤ g ⁻¹ᵁ V.1 := hUle
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.appLE_mem_pow_map_of_mem_pushforward g L d V hx ⟨U, hU⟩ hUle
  have hm2 := Ideal.mem_map_of_mem (W.presheaf.germ U w hwU).hom hm
  rw [Ideal.map_pow, Ideal.map_map] at hm2
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.map_germ_le_maximalIdeal_of_mem_support g L V U hUle w hwU hyL
  have hm3 : (W.presheaf.germ U w hwU).hom ((g.appLE V.1 U hUle).hom x) ∈
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) :=
    Ideal.pow_le_self hd.ne' (Ideal.pow_right_mono hle d hm2)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.germ_appLE, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm3
  apply hm3
  have hu := (Scheme.mem_basicOpen _ _ _ hyV).1 hyx
  exact hu.map _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.map_mem_of_valuation_section {W N : Scheme.{u}} (g : W ⟶ N) [QuasiCompact g] (L : N.IdealSheafData) (d : ℕ)
    (hval : ValuativeCriterion.Existence g)
    (V : N.affineOpens) {x : Γ(N, V.1)} (hx : x ∈ (((L.comap g) ^ d).map g).ideal V)
    (p : Ideal Γ(N, V.1)) [hp : p.IsPrime] (R K : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (φ : Γ(N, V.1) →+* R) (ιK : Γ(N, V.1) →+* K)
    (hφ : ∀ a, algebraMap R K (φ a) = ιK a) (hker : ∀ a, ιK a = 0 ↔ a ∈ p)
    (P : Scheme.{u}) (j : P ⟶ N) [IsOpenImmersion j] (s : P ⟶ W) (hsj : s ≫ g = j)
    (hyj : V.2.fromSpec ⟨p, hp⟩ ∈ Set.range j) :
    φ x ∈ (L.ideal V ^ d).map φ := by
  let f₀ : Spec (CommRingCat.of K) ⟶ N := Spec.map (CommRingCat.ofHom ιK) ≫ V.2.fromSpec
  have hrange : Set.range f₀ ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    convert hyj using 1
    show V.2.fromSpec ((Spec.map (CommRingCat.ofHom ιK)).base z) = V.2.fromSpec ⟨p, hp⟩
    refine congrArg V.2.fromSpec (PrimeSpectrum.ext (Ideal.ext fun a => ?_))
    show a ∈ Ideal.comap ιK z.asIdeal ↔ a ∈ p
    have hz : z.asIdeal = ⊥ := @Ideal.eq_bot_of_prime K _ z.asIdeal (PrimeSpectrum.isPrime z)
    rw [hz, Ideal.mem_comap, Ideal.mem_bot, hker]
  let i₁ : Spec (CommRingCat.of K) ⟶ W := IsOpenImmersion.lift j f₀ hrange ≫ s
  let i₂ : Spec (CommRingCat.of R) ⟶ N := Spec.map (CommRingCat.ofHom φ) ≫ V.2.fromSpec
  have hφK : CommRingCat.ofHom φ ≫ CommRingCat.ofHom (algebraMap R K) = CommRingCat.ofHom ιK := by
    ext a
    exact hφ a
  have hsq : i₁ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i₂ := by
    simp only [i₁, i₂, f₀, Category.assoc, hsj, IsOpenImmersion.lift_fac]
    rw [← Spec.map_comp_assoc, hφK]
  let S : ValuativeCommSq g := { R := R, K := K, i₁ := i₁, i₂ := i₂, commSq := ⟨hsq⟩ }
  obtain ⟨⟨l, -, hl2⟩⟩ := (hval S).exists_lift
  change l ≫ g = i₂ at hl2
  let c : Spec (CommRingCat.of R) := IsLocalRing.closedPoint R
  have hgw : g (l c) ∈ V.1 := by
    have : g (l c) = i₂ c := by rw [← hl2]; rfl
    rw [this]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.fromSpec_mem_self V.2 _
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, hUle⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
    (show l c ∈ g ⁻¹ᵁ V.1 from hgw) (g ⁻¹ᵁ V.1).2
  replace hUle : U ≤ g ⁻¹ᵁ V.1 := hUle
  have htop : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ l ⁻¹ᵁ U := fun z _ =>
    ((IsLocalRing.specializes_closedPoint z).map l.continuous).mem_open U.isOpen hwU
  have key : ∀ (h : Spec (CommRingCat.of R) ⟶ N) (_ : h = i₂)
      (e' : (⊤ : (Spec (CommRingCat.of R)).Opens) ≤ h ⁻¹ᵁ V.1),
      h.appLE V.1 ⊤ e' = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv := by
    rintro h rfl e'
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.appLE_specMap_comp_fromSpec V.2 (CommRingCat.ofHom φ) e'
  have hcomp : (l.appLE U ⊤ htop).hom.comp (g.appLE V.1 U hUle).hom =
      (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv).hom := by
    rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE, key _ hl2]
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.appLE_mem_pow_map_of_mem_pushforward g L d V hx ⟨U, hU⟩ hUle
  have hm2 := Ideal.mem_map_of_mem (l.appLE U ⊤ htop).hom hm
  rw [Ideal.map_pow, Ideal.map_map, ← RingHom.comp_apply, hcomp] at hm2
  have hm3 := Ideal.mem_map_of_mem (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom hm2
  have hρ : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom.comp
      (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv).hom = φ := by
    rw [← CommRingCat.hom_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [Ideal.map_pow, Ideal.map_map, ← RingHom.comp_apply, hρ] at hm3
  rw [Ideal.map_pow]
  exact hm3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePushforward.ValuationSections
