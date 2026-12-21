/-
Copyright 2026 Juan Soriano. SPDX-License-Identifier: Apache-2.0
Project led by Juan Soriano. Mathematics and code by OpenAI Codex (GPT-6).
-/
import Entropy
import Windows
import Rates
import Banks
import Sextic
import Exponent
import Critical
import Pressure
import Trial

#print axioms Escape.hellinger
#print axioms Escape.scalar
#print axioms Escape.one_split
#print axioms Escape.Tree.log_step
#print axioms Escape.Tree.chain
#print axioms Escape.Tree.total_cost
#print axioms Escape.Tree.entropy_variation
#print axioms Escape.excess_nonneg
#print axioms Escape.excess_prefix
#print axioms Escape.excess_attained
#print axioms Escape.excessive_iff
#print axioms Escape.maximal_budget
#print axioms Escape.maximal
#print axioms Escape.bessel_three
#print axioms Escape.dilatation
#print axioms Escape.strict_power
#print axioms Escape.rate
#print axioms Escape.local_gap
#print axioms Escape.growth_gap
#print axioms Escape.Banks.parameter
#print axioms Escape.Banks.choose_exponents
#print axioms Escape.Banks.diameter_step
#print axioms Escape.Banks.diameter_sum
#print axioms Escape.Banks.sample_margins
#print axioms Escape.Banks.convex_ratio
#print axioms Escape.Banks.transfer
#print axioms Escape.Banks.wave_rate
#print axioms Escape.Banks.quartic_gain
#print axioms Escape.Banks.quadrature_error
#print axioms Escape.Radial.quad_spec
#print axioms Escape.Radial.sextic_spec
#print axioms Escape.Radial.quad_roots
#print axioms Escape.Radial.sextic_roots
#print axioms Escape.Radial.quad_part
#print axioms Escape.Radial.sextic_value
#print axioms Escape.Radial.segment1
#print axioms Escape.Radial.segment2
#print axioms Escape.Radial.segment3
#print axioms Escape.Radial.segment4
#print axioms Escape.Radial.obstruction
#print axioms Escape.Radial.no_safe_radius
#print axioms Escape.Exponent.lower_rate
#print axioms Escape.Exponent.common_limit
#print axioms Escape.Exponent.parent_loss
#print axioms Escape.Exponent.exponent
#print axioms Escape.Critical.forward_bound
#print axioms Escape.Critical.forward_deriv
#print axioms Escape.Critical.forward_mean
#print axioms Escape.Critical.derivative_size
#print axioms Escape.Critical.strict_direction
#print axioms Escape.Critical.increases
#print axioms Escape.Critical.active_hull
#print axioms Escape.Critical.critical_certificate
#print axioms Escape.Critical.critical_arc
#print axioms Escape.Critical.upper_transfer
#print axioms Escape.Critical.value_error
#print axioms Escape.Pressure.System.step
#print axioms Escape.Pressure.System.upper
#print axioms Escape.Pressure.System.value_mono
#print axioms Escape.Pressure.System.nonneg
#print axioms Escape.Pressure.System.score_mono
#print axioms Escape.Pressure.System.score_smul
#print axioms Escape.Pressure.System.graft
#print axioms Escape.Pressure.System.certificate_bound
#print axioms Escape.Pressure.System.root_bound
#print axioms Escape.Pressure.System.lift_steps
#print axioms Escape.Pressure.System.discounted_nonneg
#print axioms Escape.Pressure.System.discounted_lift
#print axioms Escape.Pressure.System.sum_all
#print axioms Escape.Pressure.System.potential_lift
#print axioms Escape.Pressure.System.potential_gap
#print axioms Escape.Pressure.System.construct
#print axioms Escape.Pressure.System.characterize
#print axioms Escape.Pressure.System.bump_iter
#print axioms Escape.Pressure.System.reach_both
#print axioms Escape.Pressure.System.two_counters
#print axioms Escape.Pressure.System.log_band
#print axioms Escape.Trial.cofactor
#print axioms Escape.Trial.jacobian
#print axioms Escape.Trial.secant
#print axioms Escape.Trial.moments
#print axioms Escape.Trial.mixed
#print axioms Escape.Trial.angular_bound
#print axioms Escape.Trial.margins
#print axioms Escape.Trial.log_cost
#print axioms Escape.Trial.degree
#print axioms Escape.Trial.signed_rate
