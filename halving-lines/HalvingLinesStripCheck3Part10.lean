module

public import HalvingLinesStripData3

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate3_chunk80 : stripCertificateChunkCheck30 3 stripCertificate3 20480 = true := by
  decide +kernel

theorem stripCertificate3_chunk81 : stripCertificateChunkCheck30 3 stripCertificate3 20736 = true := by
  decide +kernel

theorem stripCertificate3_chunk82 : stripCertificateChunkCheck30 3 stripCertificate3 20992 = true := by
  decide +kernel

theorem stripCertificate3_chunk83 : stripCertificateChunkCheck30 3 stripCertificate3 21248 = true := by
  decide +kernel

theorem stripCertificate3_chunk84 : stripCertificateChunkCheck30 3 stripCertificate3 21504 = true := by
  decide +kernel

theorem stripCertificate3_chunk85 : stripCertificateChunkCheck30 3 stripCertificate3 21760 = true := by
  decide +kernel

theorem stripCertificate3_chunk86 : stripCertificateChunkCheck30 3 stripCertificate3 22016 = true := by
  decide +kernel

theorem stripCertificate3_chunk87 : stripCertificateChunkCheck30 3 stripCertificate3 22272 = true := by
  decide +kernel

end HalvingLines
