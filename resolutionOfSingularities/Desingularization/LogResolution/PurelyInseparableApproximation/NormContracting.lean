import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
universe u
namespace Desingularization.LogResolution.DeckTransformations.NormContracting

variable {E : Type u} [NormedField E] [IsUltrametricDist E] (K' : Subfield E)

def IsNormContracting (f : E →ₗ.[K'] K') : Prop := ∀ x : f.domain, ‖(f x : E)‖ ≤ ‖(x : E)‖

theorem exists_upperBound_isNormContracting (c : Set (E →ₗ.[K'] K')) (hcs : c ⊆ {f | IsNormContracting K' f}) (hch : IsChain (· ≤ ·) c)
    (y : E →ₗ.[K'] K') (hy : y ∈ c) : ∃ ub ∈ {f | IsNormContracting K' f}, ∀ z ∈ c, z ≤ ub := by
  have cne : c.Nonempty := ⟨y, hy⟩
  have hcd : DirectedOn (· ≤ ·) c := hch.directedOn
  refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
  rintro ⟨x, hx⟩
  have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
    directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
  rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with ⟨_, ⟨f, hfc, rfl⟩, hfx⟩
  have hle : f ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hfc
  have h2 := hcs hfc ⟨x, hfx⟩
  rw [hle.2 (x := ⟨x, hfx⟩) (y := ⟨x, hx⟩) rfl] at h2
  exact h2

theorem exists_norm_sub_le_of_sphericallyComplete (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (f : E →ₗ.[K'] K') (hf : IsNormContracting K' f) (x : E) :
    ∃ t : K', ∀ u : f.domain, ‖(t : E) - (f u : E)‖ ≤ ‖x - u‖ := by
  let S : Set (K' × ℝ) := Set.range fun u : f.domain => (f u, ‖x - u‖)
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  have hpair : ∀ a ∈ S, ∀ b ∈ S,
      (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩
    have hd : ‖(f u : E) - (f u' : E)‖ ≤ max ‖x - u‖ ‖x - u'‖ := by
      have h1 : (f u : E) - (f u' : E) = (f (u - u') : E) := by
        show _ = ((f.toFun (u - u') : K') : E); rw [map_sub]; rfl
      rw [h1]
      refine (hf (u - u')).trans ?_
      have : ((u - u' : f.domain) : E) = (x - u') - (x - u) := by
        rw [Submodule.coe_sub]; ring
      rw [this, sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg, max_comm]
    rcases le_total ‖x - u'‖ ‖x - u‖ with h | h
    · refine ⟨f u', ?_, Metric.mem_closedBall_self (norm_nonneg _)⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_comm, dist_eq_norm]
      exact hd.trans (max_le le_rfl h)
    · refine ⟨f u, Metric.mem_closedBall_self (norm_nonneg _), ?_⟩
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
      exact hd.trans (max_le h le_rfl)
  obtain ⟨t, ht⟩ := hK S hne hpair
  refine ⟨t, fun u => ?_⟩
  have := Set.mem_iInter₂.mp ht _ ⟨u, rfl⟩
  rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at this
  exact this

theorem isNormContracting_supSpanSingleton (f : E →ₗ.[K'] K') (hf : IsNormContracting K' f) (x : E) (hx : x ∉ f.domain) (t : K')
    (ht : ∀ u : f.domain, ‖(t : E) - (f u : E)‖ ≤ ‖x - u‖) :
    IsNormContracting K' (f.supSpanSingleton x t hx) := by
  rintro ⟨z, hz⟩
  have hz' : z ∈ f.domain ⊔ K' ∙ x := by
    rw [← LinearPMap.domain_supSpanSingleton f x t hx]; exact hz
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [LinearPMap.supSpanSingleton_apply_mk f x t hx u hu c]
  show ‖(f ⟨u, hu⟩ : E) + (c : E) * (t : E)‖ ≤ ‖u + (c : E) * x‖
  by_cases hc : c = 0
  · subst hc; simpa using hf ⟨u, hu⟩
  have hC : (c : E) ≠ 0 := by simpa using hc
  have hm : -c⁻¹ • u ∈ f.domain := f.domain.smul_mem _ hu
  have h1 := ht ⟨-c⁻¹ • u, hm⟩
  have e1 : (f ⟨-c⁻¹ • u, hm⟩ : E) = -(c : E)⁻¹ * (f ⟨u, hu⟩ : E) := by
    have : (⟨-c⁻¹ • u, hm⟩ : f.domain) = (-c⁻¹) • ⟨u, hu⟩ := rfl
    rw [this, LinearPMap.map_smul]
    simp [smul_eq_mul]
  have e2 : ((⟨-c⁻¹ • u, hm⟩ : f.domain) : E) = -(c : E)⁻¹ * u := by
    show -c⁻¹ • u = _
    rw [Algebra.smul_def]; simp; left; rfl
  rw [e1, e2] at h1
  have e3 : (f ⟨u, hu⟩ : E) + (c : E) * (t : E)
      = (c : E) * ((t : E) - -(c : E)⁻¹ * (f ⟨u, hu⟩ : E)) := by
    field_simp; ring
  have e4 : u + (c : E) * x = (c : E) * (x - -(c : E)⁻¹ * u) := by field_simp; ring
  rw [e3, e4, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

end Desingularization.LogResolution.DeckTransformations.NormContracting
