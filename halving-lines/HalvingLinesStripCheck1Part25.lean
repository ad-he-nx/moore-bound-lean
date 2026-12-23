module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk200 : stripCertificateChunkCheck30 1 stripCertificate1 51200 = true := by
  decide +kernel

theorem stripCertificate1_chunk201 : stripCertificateChunkCheck30 1 stripCertificate1 51456 = true := by
  decide +kernel

theorem stripCertificate1_chunk202 : stripCertificateChunkCheck30 1 stripCertificate1 51712 = true := by
  decide +kernel

theorem stripCertificate1_chunk203 : stripCertificateChunkCheck30 1 stripCertificate1 51968 = true := by
  decide +kernel

theorem stripCertificate1_chunk204 : stripCertificateChunkCheck30 1 stripCertificate1 52224 = true := by
  decide +kernel

theorem stripCertificate1_chunk205 : stripCertificateChunkCheck30 1 stripCertificate1 52480 = true := by
  decide +kernel

theorem stripCertificate1_chunk206 : stripCertificateChunkCheck30 1 stripCertificate1 52736 = true := by
  decide +kernel

theorem stripCertificate1_chunk207 : stripCertificateChunkCheck30 1 stripCertificate1 52992 = true := by
  decide +kernel

end HalvingLines
